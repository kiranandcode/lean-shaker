"""End-to-end tests in isolated directories with real compiler invocations."""
from pathlib import Path
import os,sys,subprocess,json,tempfile,time
from shake import HERE,require

def tests(compiler, work):
    version=subprocess.check_output([compiler,'--version'],text=True).strip()
    print(version,flush=True)
    src=work/'input'
    obj=work/'objects'
    src.mkdir()
    obj.mkdir()
    env=dict(os.environ,LEAN_PATH=str(obj),LEAN_NUM_THREADS='1')
    def make(m,text):
        p=src/(m+'.lean')
        p.write_text(text)
        subprocess.run([compiler,'-o',obj/(m+'.olean'),p.name],env=env,cwd=src,check=True)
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
    def shake(target,roots,label,bad=None):
        dest=work/label
        cmd=[sys.executable,'-B',HERE/'shake.py','--lean',compiler,'--source',src,
             '--objects',obj,'--out',dest,target,*roots]
        proc=subprocess.run(cmd,text=True,capture_output=True,env=env,cwd=work)
        if bad:
            require(proc.returncode and not dest.exists() and bad in proc.stderr,
                    (label,proc.returncode,proc.stderr,proc.stdout[:150]))
            print('rejected',label,flush=True)
            return
        require(proc.returncode==0,proc.stderr)
        return json.loads((dest/'report.json').read_bytes())
    r=shake('Example',['Tiny.checked','Tiny.answer'],'valid')
    require(r['original']==4 and r['retained']==2 and 'Tiny.fact' in r['axioms'],r)
    require('def δ' not in (work/'valid/src/Example.lean').read_text(),r)
    require('def δ' in (src/'Example.lean').read_text(),'input mutated')
    print('PASS',r['original'],r['retained'],r['declarations'],flush=True)
    shake('Example',['Tiny.answer','Tiny.unknown'],'unknown','Unknown declaration')
    make('OpenOnly','import Unused\nopen Other (spare)\ndef good : Nat := 1\n')
    shake('OpenOnly',['good'],'open','Lean failed')
    make('Drift','def chosen : Nat := 4\n')
    (src/'Drift.lean').write_text('def chosen : Nat := 5\n')
    shake('Drift',['chosen'],'stale','changed dependency')
    make('Proof','theorem established : True := True.intro\n')
    (src/'Proof.lean').write_text('axiom established : True\n')
    shake('Proof',['established'],'axiom','changed dependency')
    make('Hole','theorem hole : False := by sorry\n')
    shake('Hole',['hole'],'hole','sorryAx')
    make('Effect','initialize message : IO.Ref Nat ← IO.mkRef 1\n')
    make('Boot','import Effect\ndef alive : Nat := 2\n')
    b=shake('Boot',['alive'],'init')
    require(b['retained']==2,b)
    print('PASS initializer preserved',flush=True)

if __name__=='__main__':
    for path in sys.argv[1:]:
        with tempfile.TemporaryDirectory() as d:
            tests(str(Path(path).resolve()),Path(d))

