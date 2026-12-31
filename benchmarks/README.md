# Reproducing the comparison

Measurements on a shared Linux x86-64 host, Lean 4.36.0-nightly-2026-09-21
(ca39d2bc). Each cell is one run with a fresh output directory on the same
built input. The OS cache was left alone. The serial run preceded the
parallel run. These are observed timings, not predictions.

## Full slicing and comparison

| Rattle entry | Local modules before → after | Reachable declarations | One worker | Four workers | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| Machine.Entry | 297 → 32 | 857 | 21.280 s | 9.343 s | 2.28× |
| Linux.External.Special | 346 → 108 | 4,518 | 53.805 s | 18.758 s | 2.87× |

Times include reference scan, frontend, repair, compilation and validation
through the timer in report.json. For each pair, the emitted sources and
declarations.json matched byte for byte. Machine.Entry needed a repair
when a standalone `open Insn` lost its provider. Lean reported that open,
the slicer removed it, rebuilt its file and its dependent, then rechecked
the terms. The Linux example required no repair.

Use [Rattle at 3237c14](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56).
The input was a prebuilt 347-module subset, with X86 and X86User under a
common source directory. The same directory layout holds under the object
root. Set SRC, OBJ and LEAN to those directories and the compiler executable.
Use only trusted sources and matching artifacts.

```sh
set -eu
out=$(mktemp -d)
for j in 1 4; do
  python3 -B shake.py --lean "$LEAN" --source "$SRC" --objects "$OBJ" \
    -j "$j" --out "$out/entry-$j" --focus X86User.Machine.UserConfig \
    --focus X86User.Machine.Entry X86User.Machine.Entry \
    X86.User.readsUserCodeEntry X86.User.readsBreakpointGate X86.User.clobber
done
for j in 1 4; do
  python3 -B shake.py --lean "$LEAN" --source "$SRC" --objects "$OBJ" \
    -j "$j" --out "$out/special-$j" --focus X86User.Machine.Entry \
    X86User.Linux.External.Special X86.User.Linux.syscallReturn X86.User.Linux.xattrAt
done
for key in entry special; do
  diff -qr "$out/$key-1/src" "$out/$key-4/src"
  cmp "$out/$key-1/declarations.json" "$out/$key-4/declarations.json"
done
```

## Riemann Hypothesis header scan

At [cd18123](https://github.com/leanprover-community/riemann-hypothesis/tree/cd181234705059a5719c24808d66945e79a23cab)
the community's condensed edition contains 818 Lean files under src.
Using Main as the entry, 806 local modules were reachable through 3,582
distinct local edges. The longest local dependency chain had 43 modules.
There were 1,628 distinct imported module names outside that source root.

Lean 4.34.1, 4.37.1 and the nightly agreed on all five counts. The nightly
took 0.978 s with one process and 0.697 s with four. Each process parses a
batch. Neither project initialization nor proof elaboration is run. The
project pins 4.38.0-rc2. This is an import census only. The 12 files outside
Main's closure might be needed by other targets. No proof reduction, proof
verification or removability claim follows from this scan.

```sh
python3 benchmarks/census.py --lean "$LEAN" -j 1 "$RH/src" Main
python3 benchmarks/census.py --lean "$LEAN" -j 4 "$RH/src" Main
```

## Compiler and Lake checks

Run the tests with actual compiler paths. The scripts expect a toolchain
installation with its own bin directory. The comparison runs Lake inside
a disposable four-module package. Review the different meanings of
success in the [survey](../RESEARCH.md).

```sh
python3 -B test.py "$LEAN"
python3 -B benchmarks/compare.py "$LEAN"
```
