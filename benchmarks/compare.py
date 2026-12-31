"""Build the same four-module example with Lake and Lean Shaker."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import subprocess
import sys
import os

FILES = {
    "Base": "module\nnamespace Tiny\n@[expose] public def seed : Nat := 4\nend Tiny\n",
    "Unused": "module\nnamespace Other\n@[expose] public def spare : Nat := 7\nend Other\n",
    "Barrel": "module\npublic import Base\npublic import Unused\n",
    "Example": """module
public import Barrel
@[expose] public section
namespace Tiny
def dead : Nat := Other.spare
def answer := seed + 1
theorem checked : answer = 5 := rfl
end Tiny
""",
}

def compare(compiler):
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / 'project'
        src.mkdir()
        for name, text in FILES.items():
            (src / (name+'.lean')).write_text(text)
        (src/'lakefile.toml').write_text(
            'name = "demo"\n[[lean_lib]]\nname = "Example"\n'
            'roots = ["Example", "Base", "Unused", "Barrel"]\n')
        env = dict(os.environ, PATH=str(compiler.parent)+os.pathsep+os.environ['PATH'],
                   LEAN_NUM_THREADS='2', LEAN_SYSROOT=str(compiler.parent.parent))
        env.pop('LEAN_PATH', None)
        def lake(*args):
            subprocess.run([compiler.with_name('lake'), *args], env=env, cwd=src, check=True)
        lake('build', 'Example')
        driver = Path(__file__).resolve().parents[1] / 'shake.py'
        out = Path(tmp) / 'candidate'
        subprocess.run([sys.executable, '-B', driver, '--lean', compiler, '--source', src,
                        '--objects', src/'.lake/build/lib/lean', '--out', out,
                        'Example', 'Tiny.checked'], check=True)
        print('Lean Shaker', (out/'src/Example.lean').read_text(), flush=True)
        lake('shake', '--fix', 'Example')
        print('Lake', (src/'Example.lean').read_text(), flush=True)
        lake('build', 'Example')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', type=Path, help='real toolchain bin/lean')
    compare(parser.parse_args().compiler.resolve())
