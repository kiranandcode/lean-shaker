# lean-shaker

Keep the Lean definitions needed for a theorem or function and build a smaller
source tree. The original project stays intact. The tool asks the project's own
Lean runtime for declaration dependencies, trims selected files, then rebuilds
and compares the retained terms.

Development happens on [Mochi Forge](https://mochi.kirancodes.me/lean-shaker).
[GitHub](https://github.com/kiranandcode/lean-shaker) mirrors the public source.

Use Python 3.10+ and a working Lean 4 toolchain. The driver uses the Python
standard library. Only run it on trusted projects. Looking up source ranges
runs Lean initializers, and the build elaborates project code.

## Try it

Run this from the lean-shaker directory. The example keeps `checked`,
`answer` and `seed`. It removes `dead` and drops the `Unused` module.

```sh
set -eu
work=$(mktemp -d)
mkdir "$work/src" "$work/obj"
printf 'def seed : Nat := 4\n' > "$work/src/Base.lean"
printf 'def spare : Nat := 7\n' > "$work/src/Unused.lean"
cat > "$work/src/Example.lean" <<'LEAN'
import Base
import Unused

def answer := seed + 1
def dead := spare + 2
theorem checked : answer = 5 := rfl
LEAN
for name in Base Unused Example; do
  LEAN_PATH="$work/obj" lean --root="$work/src" -o "$work/obj/$name.olean" "$work/src/$name.lean"
done
python3 -B shake.py --source "$work/src" --objects "$work/obj" \
  --out "$work/slice" Example checked
cat "$work/slice/src/Example.lean"
```

## Use it with Lake


For a self-contained Lake project with sources in the project root,
set the output path to a new directory outside the project.

```sh
lake build
python3 /path/to/lean-shaker/shake.py \
  --source . --objects .lake/build/lib/lean --out ../slice \
  My.Library My.answer My.proof
```

The first positional argument is the entry module. All subsequent arguments
are fully qualified declaration names. The default editing scope is the
entry module. To trim an imported module instead, supply its name through
`--focus My.Helpers`. Repeat for additional modules. Unedited modules on
the remaining import paths are copied in full. Use `--dep` once per
external Lean library object directory. The driver deliberately clears
inherited search paths. Keep any extra native resources or build flags in
mind when applying a slice to a Lake project.

The successful output contains these files.

| Path | Contents |
| --- | --- |
| src | Candidate Lean sources only |
| obj | Fresh compiled modules for this compiler |
| report.json | Compiler identity, roots, module counts, edits, file digests, axioms and elapsed time |
| declarations.json | Selected transitive declarations with expression and universe tables |

Keep the original project and its licensing files. Review the candidate
before vendoring, preserve copyright notices, and rerun downstream tests.
This command never updates the original source or lands a Mochi change.

## Design

- Resolve the compiler through the project toolchain or `--lean`.
  Run both Lean helpers with this same compiler. No version table or
  hardcoded project names occur in the implementation.
- Walk transitive kernel dependencies once per declaration. Share expression
  nodes across the entire graph. Inspect compiler source ranges for the
  focused modules. Remove only recognized whole declaration spans and
  bypass unnecessary single-line local imports.
- Keep files with explicit initializers, foreign code markers or
  `-- shake: keep` conservatively. Preserve the import paths to these files.
  Rebuild the candidate in dependency order with two workers by default.
  Select a different worker count with `-j`.
- Compare reachable names, modules, kinds, universe parameters, term
  structures, proof bodies, recursor rules and axioms against the compiled
  reference. Reject missing roots, reachable sorryAx, a failed build, a
  changed graph or a changed term. Publish only after comparison succeeds.

## Boundaries

This is a proof and library source slicer. It does not prove whole-program
equivalence or guarantee a globally minimal tree. The comparison omits
metadata payloads and some declaration properties. Generated effects,
reflection, custom plugins, syntax and other clients can depend on
unselected code. A failed candidate requires review. Preserve an affected
module explicitly if needed. Use conventional module paths and one source
root. The compiler may reject complex package configurations.

The reference is the built object graph. Matching the selected declarations
does not certify source freshness for the rest of the project. Use a fresh
build and an isolated worker. Never run the helpers on untrusted projects.

## Tests

```sh
python3 test.py "$(lean --print-prefix)/bin/lean"
```

Pass additional real compiler paths to extend the matrix. The initial
matrix covers Lean 4.34.1, 4.37.1 and nightly 2026-09-21. Other Lean
versions may need API adaptations. See [runtime details](runtime-notes.md),
[prior art and limitations](RESEARCH.md).
