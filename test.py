"""End-to-end tests in isolated directories with real compiler invocations."""
from pathlib import Path
import os,sys,subprocess,json,tempfile,threading
from contextlib import contextmanager
from concurrent.futures import ThreadPoolExecutor
from shake import HERE,require

LIMIT=3 # Simultaneous Lean processes across every compiler under test.

class Budget:
    """Hand out process slots in arrival order, so a wide request cannot starve."""
    def __init__(self, size):
        self.free,self.line,self.turn=size,[],threading.Condition()

    @contextmanager
    def take(self, n):
        ticket=object()
        with self.turn:
            self.line.append(ticket)
            self.turn.wait_for(lambda: self.line[0] is ticket and self.free>=n)
            self.line.pop(0)
            self.free-=n
            self.turn.notify_all()
        try:
            yield
        finally:
            with self.turn:
                self.free+=n
                self.turn.notify_all()

budget=Budget(LIMIT)

def tests(compiler, work):
    version=subprocess.check_output([compiler,'--version'],text=True).strip()
    tag=version.split(',')[0].removeprefix('Lean (version ')
    def say(*words):
        print(f'[{tag}]',' '.join(map(str,words)),flush=True)
    say(version)
    src=work/'input'
    obj=work/'objects'
    src.mkdir()
    obj.mkdir()
    env=dict(os.environ,LEAN_PATH=str(obj),LEAN_NUM_THREADS='1')
    def make(m,text):
        p=(src/m.replace('.','/')).with_suffix('.lean')
        o=(obj/m.replace('.','/')).with_suffix('.olean')
        for x in (p,o):
            x.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(text.encode())
        with budget.take(1):
            subprocess.run([compiler,'-o',o,p.relative_to(src)],env=env,cwd=src,check=True,
                           stdout=subprocess.DEVNULL)
    def tree(d):
        return {str(p.relative_to(d)):p.read_bytes() for p in d.rglob('*') if p.is_file()}
    def shake(target,roots,label,bad=None,opts=(),mutates=False,jobs=1):
        dest=work/label
        cmd=[sys.executable,'-B',HERE/'shake.py','--lean',compiler,'--source',src,
             '--objects',obj,'--out',dest,'-j',str(jobs),*opts,target,*roots]
        before=tree(src),tree(obj)
        with budget.take(jobs):
            proc=subprocess.run(cmd,text=True,capture_output=True,env=env,cwd=work)
        require(mutates or before==(tree(src),tree(obj)),(label,'input mutated'))
        require(not list(work.glob('.lean-shake-*')),(label,'temporary files left behind'))
        if bad:
            require(proc.returncode and not dest.exists() and bad in proc.stderr,
                    (label,proc.returncode,proc.stderr,proc.stdout[:150]))
            say('rejected',label)
            return
        require(proc.returncode==0,(label,proc.stderr))
        r=json.loads((dest/'report.json').read_bytes())
        require({k[:-5].replace('/','.') for k in tree(dest/'src')}==set(r['sources']),(label,'stray source'))
        require(r['timing']['peakParallel']<=r['timing']['jobs'],(label,r['timing']))
        say('PASS',label,r['original'],r['retained'],r['declarations'],
              [x['step'] for x in r['repairs']])
        return r
    def output(label,m):
        return (work/label/'src'/m.replace('.','/')).with_suffix('.lean').read_bytes().decode()
    def steps(r):
        return [x['step'] for x in r['repairs'] if 'skipped' not in x]

    make('Base','namespace Tiny\ndef seed : Nat := 4\naxiom fact : seed = 4\nend Tiny\n')
    make('Unused','namespace Other\ndef spare : Nat := 7\nend Other\n')
    make('Barrel','import Base\nimport Unused\n')
    make('Example','''import Barrel
namespace Tiny
/-- Remove this definition, including its Unicode name. -/
def δ : Nat := Other.spare
def double (n : Nat) : Nat := n + n
def answer := double seed
theorem checked : answer = 8 := by unfold answer; rw [fact]; rfl
end Tiny
''')
    r=shake('Example',['Tiny.checked','Tiny.answer'],'valid',jobs=2)
    require(r['original']==4 and r['retained']==2 and 'Tiny.fact' in r['axioms'],r)
    require('def δ' not in output('valid','Example') and not r['repairs'],r)
    shake('Example',['Tiny.answer','Tiny.unknown'],'unknown','Unknown declaration')
    (work/'taken').mkdir()
    proc=subprocess.run([sys.executable,'-B',HERE/'shake.py','--lean',compiler,'--source',src,'--objects',obj,
                         '--out',work/'taken','Example','Tiny.answer'],text=True,capture_output=True,env=env)
    require(proc.returncode and 'output must be new' in proc.stderr and not tree(work/'taken'),proc.stderr)

    # Exact byte offsets with CRLF, multibyte text and decoys inside comments and strings.
    crlf=['/- ∀ import Unused','-/','import Base','import Unused -- λ 𝔘','','/-- Dead 𝔘 -/','def «ä β» : Nat :=',
          '  Other.spare','/- def gone : Nat := 1','-/','def text := "def gone := λ"','def ε := 1 def dead := 2 def ζ := ε','']
    make('Crlf','\r\n'.join(crlf))
    r=shake('Crlf',['text','ζ'],'crlf')
    want=list(crlf)
    want[2],want[3]='',' -- λ 𝔘'
    want[5]=want[6]=want[7]=''
    want[11]='def ε := 1   def ζ := ε'
    require(output('crlf','Crlf')=='\r\n'.join(want),repr(output('crlf','Crlf')))
    require(r['retained']==1,r)

    # Hygienic binder names must survive deletion of earlier commands.
    make('Macros','''macro "define " n:ident : command => `(def $n : Nat := 3)
define fromMacro
def dead : Nat := 1
theorem gone : dead = 1 := by decide
macro "constant" : term => `(fun x => fun y => (x : Nat) + (y : Nat))
def hygienic : Nat → Nat → Nat := constant
theorem tactic (p q : Prop) : p → q → p ∧ q := by intros; constructor <;> assumption
mutual
  def evenly : Nat → Bool
    | 0 => true
    | n+1 => oddly n
  def oddly : Nat → Bool
    | 0 => false
    | n+1 => evenly n
end
mutual
  inductive DeadA where
    | leaf
    | node (b : DeadB)
  inductive DeadB where
    | node (a : DeadA)
end
''')
    r=shake('Macros',['hygienic','tactic','evenly'],'macros')
    text=output('macros','Macros')
    require('define fromMacro' in text and 'def oddly' in text,text)
    require('DeadA' not in text and 'theorem gone' not in text and 'def dead' not in text,text)

    # A plain open left without its namespace goes away. Everything else is restored.
    make('Machine.Insn','namespace Insn\ndef width : Nat := 4\nend Insn\n')
    make('Machine.UserConfig','import Machine.Insn\nopen Insn\nnamespace Machine\ndef cfg : Nat := 1\nend Machine\n')
    r=shake('Machine.UserConfig',['Machine.cfg'],'plain-open')
    require(r['retained']==1 and steps(r)==['opens'],r)
    require('open' not in output('plain-open','Machine.UserConfig'),r)
    make('OpenOnly','import Unused\nopen Other (spare)\ndef good : Nat := 1\n')
    r=shake('OpenOnly',['good'],'open')
    require(r['retained']==2 and steps(r)==['imports'],r)
    require(output('open','OpenOnly')==(src/'OpenOnly.lean').read_text(),r)
    shake('OpenOnly',['good'],'bounded','after 0 repairs',['--repairs','0'])
    make('OpenBoth','import Base\nimport Unused\nopen Tiny Other\ndef good : Nat := seed\n')
    r=shake('OpenBoth',['good'],'open-both')
    require(r['retained']==3 and steps(r)==['opens','imports'],r)
    require('open Tiny Other' in output('open-both','OpenBoth'),r)

    # Surviving commands can need declarations that the roots do not mention.
    make('Fields','''import Unused
def initial : Nat := Other.spare
def dead : Nat := 9
structure Config where
  size : Nat := initial
def fixed : Config := {size := 2}
''')
    r=shake('Fields',['fixed'],'fields')
    require(steps(r)==['dependencies'] and r['retained']==2,r)
    require('def initial' in output('fields','Fields') and 'def dead' not in output('fields','Fields'),r)
    make('Client','import Fields\ndef unrelated : Nat := dead\ndef client : Nat := fixed.size\n')
    r=shake('Client',['client'],'client',opts=['--focus','Fields'])
    require('def dead' in output('client','Fields'),r)
    make('Anonymous','def helper : Nat := 1\ndef dead : Nat := 2\n#eval helper\ndef good : Nat := 3\n')
    r=shake('Anonymous',['good'],'anonymous')
    require(steps(r)==['source'],r)

    # Module headers keep visibility. Meta and all imports stay exactly as written.
    make('Pub','module\npublic def visible : Nat := 3\n')
    make('Extra','module\npublic def extra : Nat := 5\n')
    make('Hub','module\npublic import Pub\npublic import Extra\n')
    make('Modern','module\npublic import Hub\nimport all Extra\npublic def modern : Nat := visible\n')
    r=shake('Modern',['modern'],'modern')
    require('public import Pub\nimport all Extra\n' in output('modern','Modern') and 'Hub' in r['deletedModules'],r)
    make('Phase','module\nmeta import Extra\nimport Pub\npublic def phase : Nat := 3\n')
    r=shake('Phase',['phase'],'phase')
    require('meta import Extra\n' in output('phase','Phase') and 'import Pub' not in output('phase','Phase'),r)

    # Inputs that differ from the objects never pass.
    make('Drift','def chosen : Nat := 4\n')
    (src/'Drift.lean').write_text('def chosen : Nat := 5\n')
    shake('Drift',['chosen'],'stale','changed dependency')
    (src/'Drift.lean').write_text('def other : Nat := 4\n')
    shake('Drift',['chosen'],'stale-name','no command defines')
    (src/'Drift.lean').write_text('import Base\ndef chosen : Nat := 4\n')
    shake('Drift',['chosen'],'stale-import','imports differ')
    (src/'Drift.lean').write_text('def chosen : Nat := (\n')
    shake('Drift',['chosen'],'broken','Lean failed')
    make('Impl','def implA := 7\ndef implB := 7\n@[implemented_by implA] def wrapped := 7\n')
    r=shake('Impl',['wrapped'],'native')
    require('def implA' in output('native','Impl') and 'def implB' not in output('native','Impl'),r)
    (src/'Impl.lean').write_text('def implA := 7\ndef implB := 7\n@[implemented_by implB] def wrapped := 7\n')
    shake('Impl',['wrapped'],'native-drift','changed dependency')
    make('Hint','def payload : Nat := 4\n')
    (src/'Hint.lean').write_text('abbrev payload : Nat := 4\n')
    shake('Hint',['payload'],'hint-change','changed dependency')
    make('Moving','def chosen : Nat := 4\n')
    path=json.dumps(str(src/'Moving.lean'),ensure_ascii=False)
    # Elaborating this file rewrites it, so put the original back after compiling.
    make('Moving',f'def chosen : Nat := 4\n#eval IO.FS.writeFile {path} "def chosen : Nat := 4\\n"\n')
    (src/'Moving.lean').write_text(f'def chosen : Nat := 4\n#eval IO.FS.writeFile {path} "def chosen : Nat := 4\\n"\n')
    shake('Moving',['chosen'],'moving','source changed during the run',mutates=True)
    make('Proof','theorem established : True := True.intro\n')
    (src/'Proof.lean').write_text('axiom established : True\n')
    shake('Proof',['established'],'axiom','changed dependency')
    make('Hole','theorem hole : False := by sorry\n')
    shake('Hole',['hole'],'hole','sorryAx')
    make('Holes','instance unfinished : Inhabited Nat := sorry\ndef good : Nat := 1\n')
    shake('Holes',['good'],'unrelated-hole','sorryAx')

    make('Effect','initialize message : IO.Ref Nat ← IO.mkRef 1\n')
    make('Boot','import Effect\ndef alive : Nat := 2\n')
    r=shake('Boot',['alive'],'init')
    require(r['retained']==2,r)
    make('Comment','-- initialize and extern are only words here\ndef discarded := 6\ndef alive := 2\n')
    shake('Comment',['alive'],'comment')
    require('discarded' not in output('comment','Comment'),'comment blocked a real edit')
    make('Marked','import Unused\n-- shake: keep\ndef dead : Nat := 1\ndef alive : Nat := 2\n')
    r=shake('Marked',['alive'],'marked')
    require(output('marked','Marked')==(src/'Marked.lean').read_text() and 'preserved' in r['edits']['Marked'],r)

    # Worker count changes only timing, also when a repair round is necessary.
    names=['Leaf'+str(i) for i in range(4)]
    for i,m in enumerate(names):
        make(m,f'import Unused\nopen Other\ndef leaf{i} : Nat := {i}\ndef dead{i} : Nat := spare\n')
    make('Top',''.join(f'import {m}\n' for m in names)+'def top : Nat := leaf0 + leaf1 + leaf2 + leaf3\n')
    focus=[x for m in ['Top',*names] for x in ('--focus',m)]
    serial=shake('Top',['top'],'serial',opts=focus)
    parallel=shake('Top',['top'],'parallel',opts=focus,jobs=3)
    require(serial['retained']==5 and steps(serial)==['opens']*4,serial)
    require(serial['timing']['peakParallel']==1 and 1<parallel['timing']['peakParallel']<=3,
            (serial['timing'],parallel['timing']))
    require(tree(work/'serial/src')==tree(work/'parallel/src'),'worker count changed the sources')
    require((work/'serial/declarations.json').read_bytes()==(work/'parallel/declarations.json').read_bytes(),
            'worker count changed the evidence')
    for r in (serial,parallel):
        for key in ('timing','seconds','buildSeconds'):
            del r[key]
    require(serial==parallel,(serial,parallel))
    say('PASS serial and parallel agree')

def isolated(path):
    with tempfile.TemporaryDirectory() as d:
        tests(str(Path(path).resolve()),Path(d))

if __name__=='__main__':
    require(len(sys.argv)>1,'pass at least one Lean executable')
    with ThreadPoolExecutor(LIMIT) as pool:
        for f in [pool.submit(isolated,path) for path in sys.argv[1:]]:
            f.result()
