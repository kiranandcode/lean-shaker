#!/usr/bin/env python3
"""Slice one Lean module and its local imports around named proof or definition roots."""
import argparse
import hashlib
import heapq
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

HERE = Path(__file__).resolve().parent
# Repairs in order. Each module walks this list once, so repair always terminates.
STEPS = ('opens', 'dependencies', 'imports', 'source', 'upstream-imports', 'upstream-source')
IMPORTS, SOURCE = 1, 2

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def relative(m, extension='.lean'):
    parts=m.split('.')
    require(all(p and all(c.isalnum() or c in "_'" for c in p) for p in parts), 'unsupported module name '+m)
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

class Compiler:
    """One Lean executable. Every process uses a single thread and counts towards the peak."""
    def __init__(self, exe, clean, deps, cwd):
        self.exe,self.clean,self.deps,self.cwd=exe,clean,deps,cwd
        self.lock=threading.Lock()
        self.active=self.peak=0

    def env(self, objects):
        return dict(self.clean,LEAN_PATH=os.pathsep.join(map(str,[objects,*self.deps])))

    def run(self, args, objects, cwd=None):
        with self.lock:
            self.active+=1
            self.peak=max(self.peak,self.active)
        start=time.monotonic()
        try:
            p=subprocess.run([self.exe,*args],env=self.env(objects),cwd=cwd or self.cwd,
                             stdin=subprocess.DEVNULL,capture_output=True)
        finally:
            with self.lock:
                self.active-=1
        p.stdout,p.stderr=(x.decode('utf-8','replace') for x in (p.stdout,p.stderr))
        return p,time.monotonic()-start

    def inspect(self, objects, adapter, args):
        p,elapsed=self.run(['--run',HERE/adapter,*args],objects)
        require(not p.returncode,f'Lean failed: {adapter} {args[0]}\n'+(p.stdout+p.stderr)[-1400:])
        return json.loads(p.stdout),elapsed

def validated(doc, module, data, direct, lean):
    """Accept a front-end report only if it describes exactly these bytes and this object."""
    def boundary(i):
        return i==len(data) or data[i]&0xC0!=0x80
    def ordered(rows, low, high):
        for row in rows:
            a,b=row['start'],row['end']
            require(type(a) is int and type(b) is int and low<=a<b<=high and boundary(a) and boundary(b),
                    'invalid source span in '+module)
            low=b
    require(doc['module']==module and doc['lean']==lean,'front end mismatch for '+module)
    head=doc['headerEnd']
    require(type(head) is int and 0<=head<=len(data),'invalid header span in '+module)
    ordered(doc['imports'],0,head)
    ordered(doc['commands'],head,len(data))
    require({r['module'] for r in doc['imports']}|{'Init'}==set(direct)|{'Init'},
            'stale source, imports differ from the compiled object: '+module)
    names=[n for row in doc['commands'] for n in row['names']]
    require(len(names)==len(set(names)),'ambiguous command ownership in '+module)
    require(all(r['role'] in ('open','declaration','keep') for r in doc['commands']),
            'unknown command role in '+module)
    return doc

def retained(doc, live):
    return [r for r in doc['commands'] if r['role']!='declaration' or not live.isdisjoint(r['names'])]

def edit(data, module, doc, live, graph, used, dropped, imports):
    """Cut only whole parsed commands and single ordinary imports. Offsets are original bytes."""
    kept=[r for r in retained(doc,live) if r['start'] not in dropped]
    keeping={r['start'] for r in kept}
    cuts=[]
    for row in doc['commands']:
        if row['start'] not in keeping:
            # Keep line endings so that surviving commands stay on their original lines.
            ends=bytes(c for c in data[row['start']:row['end']] if c in b'\r\n')
            cuts.append((row['start'],row['end'],ends or b' '))
    parents=graph[module]
    rows={}
    for row in doc['imports']:
        rows.setdefault(row['module'],[]).append(row)
    # Anything other than one plain import, such as meta or all, stays as written.
    take=[] if imports else [
        v[0] for m,v in rows.items() if len(v)==1 and m in parents and m not in used
        and v[0]['phase']=='normal' and not v[0]['all']]
    keep=parents-{r['module'] for r in take}
    covered=closure(graph,keep)
    replaced={}
    newline=b'\r\n' if b'\r\n' in data[:doc['headerEnd']] else b'\n'
    for row in sorted(take,key=lambda r:r['start']):
        # Bypass barrel imports. Preserve order and visibility for each replacement.
        need=(closure(graph,[row['module']]) & used)-covered
        indirect=closure(graph,(parent for m in need for parent in graph[m]))
        add=sorted(need-indirect)
        prefix='public import ' if row['explicitPublic'] else 'import '
        cuts.append((row['start'],row['end'],newline.join((prefix+x).encode() for x in add)))
        replaced[row['module']]=add
        keep.update(add)
        covered.update(closure(graph,add))
    out=[]
    shifts=[]
    at=delta=0
    for a,b,text in sorted(cuts):
        out+=[data[at:a],text]
        delta+=len(text)-(b-a)
        shifts.append((a,delta))
        at=b
    out.append(data[at:])
    def moved(i):
        return i+next((d for a,d in reversed(shifts) if a<i),0)
    opens=[(moved(r['start']),moved(r['end']),r['start']) for r in kept if r['role']=='open']
    deleted=[n for r in doc['commands'] if r['role']=='declaration' and r['start'] not in keeping
             for n in r['names']]
    summary=dict(deleted=deleted,replaced=replaced,
                 opens=[data[r['start']:r['end']].decode() for r in doc['commands'] if r['start'] in dropped])
    return b''.join(out),keep,summary,opens

def errors(output, data):
    """Byte offsets of the JSON errors that Lean reported for one candidate file."""
    lines=data.split(b'\n')
    found=[]
    for line in output.splitlines():
        try:
            row=json.loads(line)
            if row['severity']=='error':
                at=row['pos']['line']-1
                offset=sum(len(x)+1 for x in lines[:at])
                found.append(offset+len(lines[at].decode()[:row['pos']['column']].encode()))
        except (ValueError,KeyError,TypeError,IndexError):
            continue
    return found

def has_sorry(output):
    for line in output.splitlines():
        try:
            row=json.loads(line)
            text=str(row['data'])
            if row.get('kind')=='hasSorry' or text.startswith('declaration uses') and 'sorry' in text:
                return True
        except (ValueError,KeyError,TypeError,AttributeError):
            pass
        if 'sorryAx' in line:
            return True
    return False

def purge(directory, module):
    path=directory/relative(module)
    if path.parent.is_dir():
        for p in path.parent.glob(path.stem+'.*'):
            if p.is_file():
                p.unlink()

class Builder:
    """Build candidates into one private tree, reusing objects whose inputs did not change."""
    def __init__(self, compiler, src, obj, jobs, pool):
        self.compiler,self.src,self.obj,self.jobs,self.pool=compiler,src,obj,jobs,pool
        self.good={}
        self.written=set()
        self.seconds={}
        self.rounds=[]

    def build(self, texts, graph):
        """Finish everything possible before reporting failures. The result is independent of -j."""
        dirty=set()
        downstream={m:[] for m in graph}
        order=list(TopologicalSorter(graph).static_order())
        for m in order:
            for d in graph[m]:
                downstream[d].append(m)
            if self.good.get(m)!=texts[m] or graph[m]&dirty:
                dirty.add(m)
        for m in dirty|(self.written-set(graph)):
            purge(self.src,m)
            purge(self.obj,m)
            self.good.pop(m,None)
        self.written=set(graph)
        # Longest remaining path first, with file size as the cost estimate.
        rank={}
        for m in reversed(order):
            rank[m]=2000+len(texts[m])+max((rank[d] for d in downstream[m]),default=0)
        for m in dirty:
            for path in (self.src/relative(m),self.obj/relative(m)):
                path.parent.mkdir(parents=True,exist_ok=True)
            (self.src/relative(m)).write_bytes(texts[m])
        def task(m):
            return self.compiler.run(['-j1','--json','-o',self.obj/relative(m,'.olean'),relative(m)],
                                     self.obj,self.src)
        start=time.monotonic()
        todo=TopologicalSorter({m:graph[m]&dirty for m in dirty})
        todo.prepare()
        queue,active,failed=[],{},{}
        peak=0
        while todo.is_active():
            for m in todo.get_ready():
                heapq.heappush(queue,(-rank[m],m))
            while queue and len(active)<self.jobs:
                m=heapq.heappop(queue)[1]
                active[self.pool.submit(task,m)]=m
            peak=max(peak,len(active))
            if not active:
                break # Only modules above a failure are left.
            for f in wait(active,return_when=FIRST_COMPLETED).done:
                m=active.pop(f)
                p,elapsed=f.result()
                self.seconds[m]=round(elapsed,3)
                if p.returncode:
                    failed[m]=p
                else:
                    require(not has_sorry(p.stdout+p.stderr),'candidate uses sorryAx: '+m)
                    self.good[m]=texts[m]
                    todo.done(m)
        self.rounds.append(dict(seconds=round(time.monotonic()-start,3),compiled=len(dirty),
                                peak=peak,failed=sorted(failed)))
        return failed

    def critical(self, graph):
        """Seconds along the slowest chain of the final tree."""
        total={}
        for m in TopologicalSorter(graph).static_order():
            total[m]=self.seconds[m]+max((total[d] for d in graph[m]),default=0)
        return round(max(total.values()),3)

class Slice:
    """The current edit plan. Repairs only ever restore source or drop a failing plain open."""
    def __init__(self, target, focus, data, graph, live, used, analyze, scan, extra):
        self.target,self.focus,self.data,self.original=target,focus,data,graph
        self.live,self.used,self.analyze,self.scan=set(live),set(used),analyze,scan
        self.extra=extra
        self.docs={}
        self.dropped={m:set() for m in focus}
        self.level=dict.fromkeys(focus,0)
        self.stage={}
        self.log=[]

    def plan(self):
        self.graph=dict(self.original)
        self.texts=dict(self.data)
        self.edits,self.opens={},{}
        for m in [m for m in TopologicalSorter(self.original).static_order() if m in self.focus]:
            if self.level[m]==SOURCE:
                self.edits[m]=dict(deleted=[],replaced={},opens=[])
                continue
            self.texts[m],self.graph[m],self.edits[m],self.opens[m]=edit(
                self.data[m],m,self.docs[m],self.live,self.graph,self.used,
                self.dropped[m],self.level[m]>=IMPORTS)
        self.selected=closure(self.graph,[self.target])
        require(self.used<=self.selected,'pruning would remove a kernel dependency')
        return {m:self.texts[m] for m in self.selected},{m:self.graph[m] for m in self.selected}

    def restore(self, modules, level):
        """Undo edits up to a level. Report whether this repair round changed any of them."""
        for m in modules & self.focus:
            if self.level[m]<level:
                self.level[m]=level
                e=self.edits[m]
                self.dropped[m]=set()
                if e['replaced'] or e['opens'] or level==SOURCE and self.texts[m]!=self.data[m]:
                    self.altered.add(m)
        return bool(modules & self.altered)

    def dependencies(self, m):
        """Restore what the compiled form of the surviving commands in this file refers to."""
        if m not in self.docs:
            self.docs[m]=self.analyze([m])[m]
        rows=retained(self.docs[m],self.live) if m in self.focus else self.docs[m]['commands']
        done=set()
        # Recover the compiler's recorded elaboration uses as Lake does.
        need=set()
        modules=set(self.extra.get(m, ())) & self.original.keys()
        while True:
            names={n for r in rows for n in r['names']}-done
            if not names:
                break
            done|=names
            found,owners=self.scan(sorted(names))
            need|=found
            modules|=owners
            # A restored command also brings back siblings with dependencies of their own.
            rows=[r for f in self.focus if self.level[f]<SOURCE for r in self.docs[f]['commands']
                  if r['role']=='declaration' and self.before[0].isdisjoint(r['names'])
                  and not need.isdisjoint(r['names'])]
        self.live|=need
        self.used|=modules
        return self.differs(need,modules)

    def differs(self, need, modules):
        live,used=self.before
        return bool(modules-used) or any(
            r['role']=='declaration' and live.isdisjoint(r['names']) and not need.isdisjoint(r['names'])
            for f in self.focus if self.level[f]<SOURCE for r in self.docs[f]['commands'])

    def apply(self, step, m, where):
        upstream=closure(self.original,[m])-{m}
        if step=='opens':
            bad={i for a,b,i in self.opens.get(m,()) if any(a<=w<b for w in where)}
            if bad:
                self.dropped[m]|=bad
            return bool(bad)
        if step=='dependencies':
            try:
                return self.dependencies(m)
            except ValueError as e:
                # Unprintable names and files with effects may defeat this scan. Restore more instead.
                self.log.append(dict(module=m,step=step,skipped=str(e)[-300:]))
                return False
        return self.restore(upstream if step.startswith('upstream') else {m},
                            IMPORTS if step.endswith('imports') else SOURCE)

    def repair(self, failed):
        self.before=set(self.live),set(self.used)
        self.altered=set()
        for m,p in sorted(failed.items()):
            text=(p.stdout+p.stderr)[-1400:]
            where=errors(p.stdout,self.texts[m])
            require(p.returncode==1 and where,f'Lean failed: {m}\n{text}')
            while True:
                at=self.stage.get(m,0)
                require(at<len(STEPS),f'Lean failed: {m}\n{text}')
                self.stage[m]=at+1
                if self.apply(STEPS[at],m,where):
                    self.log.append(dict(module=m,step=STEPS[at]))
                    break

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for key in ['source','objects','out']:
        p.add_argument('--'+key,required=True,type=Path)
    p.add_argument('--lean',default='lean',help='Lean executable for this project')
    p.add_argument('--dep',action='append',default=[],type=Path,help='external object directory')
    p.add_argument('--focus',action='append',help='module to edit, default is the entry module')
    p.add_argument('-j',type=int,default=2,help='maximum simultaneous Lean processes')
    p.add_argument('--repairs',type=int,default=8,help='maximum rebuilds after a failed candidate')
    p.add_argument('module')
    p.add_argument('roots',nargs='+')
    args=p.parse_args()
    start=time.monotonic()
    require(args.j>0,'positive worker count required')
    require(args.repairs>=0,'repair count cannot be negative')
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
    q=subprocess.run([args.lean,'--print-prefix'],env=clean,text=True,capture_output=True)
    require(not q.returncode,'Lean failed: --print-prefix\n'+q.stderr[-1400:])
    prefix=Path(q.stdout.strip()).resolve()
    clean.update(LEAN_SYSROOT=str(prefix),PATH=str(prefix/'bin')+os.pathsep+clean['PATH'])
    target=args.module
    focus=list(dict.fromkeys(args.focus or [target]))
    roots=[target,*args.roots]
    timing=dict(analysis={})
    with tempfile.TemporaryDirectory(dir=out.parent,prefix='.lean-shake-') as d, \
            ThreadPoolExecutor(args.j) as pool:
        work=Path(d)/'slice'
        frozen=Path(d)/'input'
        work.mkdir()
        frozen.mkdir()
        compiler=Compiler(prefix/'bin/lean',clean,deps,Path(d))
        # Freeze sources first. Analysis, edits and digests all describe these bytes.
        data={}
        def freeze(m):
            if m not in data:
                path=frozen/relative(m)
                path.parent.mkdir(parents=True,exist_ok=True)
                raw=(source/relative(m)).read_bytes()
                path.write_bytes(raw)
                data[m]=raw
            return data[m]
        def frontend(m):
            doc,elapsed=compiler.inspect(objects,'Frontend.lean',[frozen/relative(m),m])
            timing['analysis'][m]=round(elapsed,3)
            return doc
        def marked(m):
            # A keep directive can only prevent edits.
            return b'shake:keep' in b''.join(freeze(m).split())
        reference=pool.submit(compiler.inspect,objects,'Runtime.lean',roots)
        # Unknown focus names are reported below, after the reference is available.
        editable={m for m in focus if (source/relative(m)).is_file() and not marked(m)}
        early={m:pool.submit(frontend,m) for m in sorted(editable,key=lambda m:(-len(data[m]),m))}
        try:
            old,elapsed=reference.result()
        except BaseException:
            for f in early.values():
                f.cancel()
            raise
        timing['reference']=round(elapsed,3)
        local={m for m in old['imports'] if (objects/relative(m,'.olean')).is_file()}
        require({target,*focus}<=local,'entry or focus absent from project objects')
        for dep in deps:
            require(not any((dep/relative(m,'.olean')).exists() for m in local),
                    'external path shadows a project object')
        graph={m:set(old['direct'][m]) & local for m in local}
        a={row['name']:row for row in old['declarations']}
        require(len(a)==len(old['declarations']),'ambiguous printed declaration names')
        require('sorryAx' not in a,'root depends on sorryAx')
        used=set(old['modules']) & local
        # Initializers can have effects even when no expression mentions them.
        # Keep the entire import path to such modules. Also retain explicit keep markers.
        registrations=old['registrations']
        pinned={m for m in sorted(local) if marked(m)}
        pinned.update(local.intersection(registrations['effects']))
        editable-=pinned
        for m in TopologicalSorter(graph).static_order():
            if graph[m] & pinned:
                pinned.add(m)
        used.update(pinned)

        def check(m, doc):
            validated(doc,m,data[m],old['direct'][m],old['lean'])
            owned={n for row in doc['commands'] for n in row['names']}
            missing=sorted(n for n,row in a.items() if row['module']==m and n not in owned)
            require(not missing,'stale source, no command defines '+str(missing[:6]))
            return doc
        def analyze(modules):
            jobs={m:pool.submit(frontend,m) for m in modules}
            return {m:check(m,f.result()) for m,f in jobs.items()}
        def scan(names):
            doc,_=pool.submit(compiler.inspect,objects,'Runtime.lean',[target,*names]).result()
            return {row['name'] for row in doc['declarations']},set(doc['modules']) & local
        state=Slice(target,editable,data,graph,a,used,analyze,scan,registrations["extra"])
        for m,f in early.items():
            if m in editable:
                state.docs[m]=check(m,f.result())
            else:
                f.cancel()
        timing['prepare']=round(time.monotonic()-start,3)

        before=time.monotonic()
        src,obj=work/'src',work/'obj'
        src.mkdir()
        obj.mkdir()
        builder=Builder(compiler,src,obj,args.j,pool)
        texts,chosen=state.plan()
        while failed:=builder.build(texts,chosen):
            m,bad=min(failed.items())
            require(len(builder.rounds)<=args.repairs,
                    f'Lean failed: {m} after {len(builder.rounds)-1} repairs\n'+(bad.stdout+bad.stderr)[-1400:])
            state.repair(failed)
            texts,chosen=state.plan()
        after=time.monotonic()
        selected=state.selected
        for root in (src,obj):
            for path in sorted((x for x in root.rglob('*') if x.is_dir()),reverse=True):
                if not any(path.iterdir()):
                    path.rmdir()
        require({x.relative_to(src) for x in src.rglob('*') if x.is_file()}=={relative(m) for m in selected}
                and all((src/relative(m)).read_bytes()==texts[m] for m in selected),
                'candidate source changed while building')

        new,elapsed=compiler.inspect(obj,'Runtime.lean',roots)
        timing['validate']=round(elapsed,3)
        b={row['name']:row for row in new['declarations']}
        require(len(b)==len(new['declarations']),'ambiguous printed declaration names')
        changes=sorted(n for n in set(a)|set(b) if a.get(n)!=b.get(n))
        require(not changes,'changed dependency or expression fingerprint '+str(changes[:6]))
        for key in ('expressions','levels'):
            require(old[key]==new[key],'changed dependency in '+key)
        require(set(new['imports']) & local == selected,'unexpected local imports')
        require(set(new['imports'])<=set(old['imports']),'unexpected external imports')
        require(set(new['registrations']['effects']) == set(registrations['effects']),
                'changed modules with initializers or native attributes')
        for m in sorted(local):
            require((source/relative(m)).read_bytes()==data[m],'source changed during the run: '+m)
        edits={m:state.edits.get(m) or dict(preserved='compiler registration or explicit keep')
               for m in focus}
        version,_=compiler.run(['--version'],obj)
        require(not version.returncode,'Lean failed: --version')
        timing.update(rounds=builder.rounds,modules={m:builder.seconds[m] for m in selected},
                      criticalPath=builder.critical(chosen),jobs=args.j,peakParallel=compiler.peak)
        result=dict(schema=2,lean=old['lean'],compiler=version.stdout.strip(),
                    module=target,roots=args.roots,original=len(local),retained=len(selected),
                    deletedModules=sorted(local-selected),edits=edits,repairs=state.log,
                    sources={m:dict(input=digest(data[m]),output=digest(texts[m])) for m in sorted(selected)},
                    declarations=len(a),axioms=sorted(n for n,row in a.items() if row['kind']=='axiom'),
                    timing=timing,buildSeconds=round(after-before,3),
                    seconds=round(time.monotonic()-start,3))
        (work/'report.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
        evidence=dict(declarations=a,levels=new['levels'],expressions=new['expressions'])
        (work/'declarations.json').write_text(json.dumps(evidence,sort_keys=True)+'\n')
        require(not out.exists() and not out.is_symlink(),'output appeared while building')
        work.rename(out)
    print(json.dumps({k:v for k,v in result.items() if k not in ('sources','deletedModules')}))

if __name__=='__main__':
    try:
        main()
    except (OSError,ValueError,KeyError) as e:
        sys.exit(str(e))
