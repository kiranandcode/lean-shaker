#!/usr/bin/env python3
"""Slice one Lean module and its local imports around named proof or definition roots."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

HERE = Path(__file__).resolve().parent
HEADER = re.compile(r"((?:public )?import )([\w.']+)([ \t]*(?:--.*)?)")
DECL = re.compile(r"(?:/--.*?-/\s*)?(?:(?:public|private|protected|noncomputable) )*"
                  r"(?:def|theorem|lemma|abbrev|structure|inductive)\s+([\w.']+)", re.S)

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def relative(m, extension='.lean'):
    parts=m.split('.')
    require(all(re.fullmatch(r"[\w']+",p) for p in parts), 'unsupported module name '+m)
    return Path(*parts).with_suffix(extension)

def closure(graph, roots):
    found=set()
    stack=list(roots)
    while stack:
        k=stack.pop()
        if k not in found:
            found.add(k)
            stack.extend(graph.get(k, ()))
    return found

def edit(text, module, positions, wanted, graph, used):
    """Only whole compiler spans and single ordinary imports are candidates."""
    lines=text.split('\n')
    live=set()
    edits=[]
    for row in positions:
        start,col,end,last=row['span']
        if row['name'] in wanted:
            live.update(range(start-1,end))
            continue
        if col or end>len(lines) or lines[end-1][last:].strip():
            continue
        block='\n'.join(lines[start-1:end])
        decl=DECL.match(block)
        if decl and row['name'].split('.')[-1]==decl[1].split('.')[-1]:
            edits.append((start-1,end,row['name']))
    removed=[]
    for a,b,n in sorted(edits):
        if live.isdisjoint(range(a,b)) and any(lines[a:b]):
            lines[a:b]=['']*(b-a)
            removed.append(n)

    parents=graph[module]
    candidates={}
    for i,line in enumerate(lines):
        match=HEADER.fullmatch(line)
        if match and match[2] in parents and match[2] not in used and not match[3].strip():
            candidates.setdefault(match[2],[]).append((i,match[1]))
    take={m:v[0] for m,v in candidates.items() if len(v)==1}
    keep=parents-set(take)
    covered=closure(graph,keep)
    changes={}
    for name,(i,prefix) in sorted(take.items(),key=lambda pair:pair[1][0]):
        # Bypass barrel imports. Preserve order and visibility for each replacement.
        need=(closure(graph,[name]) & used)-covered
        indirect=closure(graph, (parent for m in need for parent in graph[m]))
        add=sorted(need-indirect)
        lines[i]='\n'.join(prefix+x for x in add)
        changes[name]=add
        keep.update(add)
        covered.update(closure(graph,add))
    return '\n'.join(lines),keep,dict(deleted=removed,replaced=changes)

def run(cmd, env, cwd):
    p=subprocess.run(cmd,env=env,cwd=cwd,text=True,capture_output=True)
    if p.returncode or ("--run" not in cmd and re.search(r"declaration uses .sorry.|sorryAx",p.stdout+p.stderr)):
        raise ValueError('Lean failed: '+' '.join(map(str,cmd[:5]))+'\n'+(p.stdout+p.stderr)[-1400:])
    return p.stdout

def inspect(lean, env, cwd, adapter, args):
    raw=run([lean,'--run',HERE/adapter,*args],env,cwd)
    return json.loads(raw)

def compile_tree(lean,env,src,obj,graph,jobs):
    def task(m):
        dest=obj/relative(m,'.olean')
        dest.parent.mkdir(exist_ok=True,parents=True)
        run([lean,'-j1','-o',dest,relative(m)],env,src)
    order=TopologicalSorter(graph)
    order.prepare()
    with ThreadPoolExecutor(jobs) as pool:
        active={}
        queue=[]
        while order.is_active():
            queue.extend(order.get_ready())
            while queue and len(active)<jobs:
                m=queue.pop()
                active[pool.submit(task,m)]=m
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                f.result()
                order.done(active.pop(f))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ['source','objects','out']:
        p.add_argument('--'+key,required=True,type=Path)
    p.add_argument('--lean',default='lean',help='Lean executable for this project')
    p.add_argument('--dep',action='append',default=[],type=Path,help='external object directory')
    p.add_argument('--focus',action='append',help='module to edit, default is the entry module')
    p.add_argument('-j',type=int,default=2)
    p.add_argument('module')
    p.add_argument('roots',nargs='+')
    args=p.parse_args()
    start=time.monotonic()
    require(args.j>0,'positive worker count required')
    require(not args.out.is_symlink(),'output cannot be a symlink')
    source,objects,out=[x.resolve() for x in (args.source,args.objects,args.out)]
    deps=[x.resolve() for x in args.dep]
    require(not out.exists() and out.parent.is_dir(),'output must be new with existing parent')
    require(all(not out.is_relative_to(d) for d in [source,objects,*deps]),'output overlaps input')
    require(all(d.is_dir() for d in [source,objects,*deps]),'missing input directory')
    require(all(not objects.is_relative_to(d) and not d.is_relative_to(objects) for d in deps),
            'external dependencies must exclude the original objects')
    # Resolve elan here in the project directory, before changing the working directory.
    clean=dict(os.environ,LEAN_NUM_THREADS='1')
    for key in ('LEAN_SYSROOT','LEAN_PATH','LEAN_SRC_PATH'):
        clean.pop(key,None)
    prefix=Path(run([args.lean,'--print-prefix'],clean,Path.cwd()).strip()).resolve()
    lean=prefix/'bin/lean'
    clean.update(LEAN_SYSROOT=str(prefix),PATH=str(prefix/'bin')+os.pathsep+clean['PATH'])
    def environment(path):
        return dict(clean,LEAN_PATH=os.pathsep.join(map(str,[path,*deps])))
    target=args.module
    focus=list(dict.fromkeys(args.focus or [target]))
    roots=[target,*args.roots]
    reference=environment(objects)
    with tempfile.TemporaryDirectory(dir=out.parent,prefix='.lean-shake-') as d:
        work=Path(d)
        old=inspect(lean,reference,work,'Runtime.lean',roots)
        local={m for m in old['imports'] if (objects/relative(m,'.olean')).is_file()}
        require({target,*focus}<=local,'entry or focus absent from project objects')
        for dep in deps:
            require(not any((dep/relative(m,'.olean')).exists() for m in local),
                    'external path shadows a project object')
        graph={m:set(old['direct'][m]) & local for m in local}
        wanted={x['name'] for x in old['declarations']}
        require('sorryAx' not in wanted,'root depends on sorryAx')
        used=set(old['modules']) & local
        # Initializers can have effects even when no expression mentions them.
        # Keep the entire import path to such modules. Also retain explicit keep markers.
        effects=re.compile(r'\b(?:builtin_initialize|initialize|implemented_by|extern)\b|shake:\s*keep')
        pinned={m for m in local if effects.search((source/relative(m)).read_text())}
        for m in TopologicalSorter(graph).static_order():
            if graph[m] & pinned:
                pinned.add(m)
        used.update(pinned)
        positions=inspect(lean,reference,work,'Ranges.lean',[target,*focus])
        edits={}
        texts={}
        for m in focus:
            orig=(source/relative(m)).read_text()
            if effects.search(orig):
                edits[m]=dict(preserved='possible runtime effects or explicit keep')
                continue
            rows=[row for row in positions if row['module']==m]
            texts[m],graph[m],edits[m]=edit(orig,m,rows,wanted,graph,used)
        selected=closure(graph,[target])
        require(used<=selected,'pruning would remove a kernel dependency')
        src=work/'src'
        obj=work/'obj'
        obj.mkdir()
        hashes={}
        for m in sorted(selected):
            f=relative(m)
            oldfile=source/f
            dest=src/f
            dest.parent.mkdir(parents=True,exist_ok=True)
            if m in texts:
                dest.write_text(texts[m])
            else:
                shutil.copyfile(oldfile,dest)
            hashes[m]=dict(input=digest(oldfile),output=digest(dest))
        before=time.monotonic()
        compile_tree(lean,environment(obj),src,obj,{m:graph[m] for m in selected},args.j)
        after=time.monotonic()
        new=inspect(lean,environment(obj),work,'Runtime.lean',roots)
        def index(doc):
            return {row['name']:row for row in doc['declarations']}
        a,b=index(old),index(new)
        require(len(a)==len(old['declarations']) and len(b)==len(new['declarations']),
                'ambiguous printed declaration names')
        changes=sorted(n for n in set(a)|set(b) if a.get(n)!=b.get(n))
        require(not changes,'changed dependency or expression fingerprint '+str(changes[:6]))
        for key in ('expressions','levels'):
            require(old[key]==new[key],'changed dependency in '+key)
        require(set(new['imports']) & local == selected,'unexpected local imports')
        require(set(new['imports'])<=set(old['imports']),'unexpected external imports')
        result=dict(schema=1,lean=old['lean'],compiler=run([lean,'--version'],clean,work).strip(),
                    module=target,roots=args.roots,original=len(local),retained=len(selected),
                    deletedModules=sorted(local-selected),edits=edits,sources=hashes,
                    declarations=len(a),axioms=sorted(n for n,row in a.items() if row['kind']=='axiom'),
                    buildSeconds=round(after-before,3),seconds=round(time.monotonic()-start,3))
        (work/'report.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
        evidence=dict(declarations=a,levels=new['levels'],expressions=new['expressions'])
        (work/'declarations.json').write_text(json.dumps(evidence,sort_keys=True)+'\n')
        require(not out.exists(),'output appeared while building')
        work.rename(out)
    print(json.dumps({k:v for k,v in result.items() if k not in ('sources','deletedModules')}))

if __name__=='__main__':
    try:
        main()
    except (OSError,ValueError,KeyError) as e:
        sys.exit(str(e))

