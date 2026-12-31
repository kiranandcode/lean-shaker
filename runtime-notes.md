# Lean runtime dependency scan

Run the scanner under the target project's Lean with its compiled dependencies
on the search path. A Lake project can use the following command.

```sh
lake env lean --run /path/to/Runtime.lean My.Module My.root My.other
```

The running compiler initializes the search path. The scanner uses
`Lean.importModules` and the environment's module index and constant information.
It does not parse binary files or look up a second Lean on PATH. Use trusted
compiled inputs and the same compiler that produced them. Unknown module or
declaration names fail the scan. Use fully qualified names. Private roots
require their internal name, such as `_private.Public.0.Demo.aux`.

The single JSON object includes these fields.

| Field | Meaning |
| --- | --- |
| lean | Lean version reported by the running compiler |
| roots | Requested declaration names in input order |
| imports | Every loaded module, including the target |
| direct | Direct import names by module with duplicate names collapsed |
| registrations | Modules with effect registrations and extra elaboration uses by module |
| modules | Modules owning at least one retained declaration |
| declarations | Retained names sorted by Lean name order, owners, kinds and term references |
| expressions | Shared expression nodes, indexed from zero |
| levels | Shared universe nodes, indexed from zero |

## Comparing retained terms

Use the same compiler for both scans. Compare declarations, expressions and
levels together. Node numbers refer only to tables in the same report.
Each declaration has a typeId and a nullable valueId. Each recursor rule
has ctor, nfields and rhsId. These IDs refer to expressions. Name components
in nameParts and levelParams are JSON strings or numbers, so numeric name
components are distinct from string components. The readable name and module
strings support source lookup.

Arrays start with a tag followed by fields in the order below. Child nodes
always have lower indices. Name means an array of name components.

| Expression tag | Fields |
| --- | --- |
| bvar | De Bruijn index |
| fvar, mvar | Name |
| sort | Level ID |
| const | Name, list of level IDs |
| app | Function ID, argument ID |
| lam, forall | Binder name, binder annotation, domain ID, body ID |
| let | Name, nondependent flag, type ID, value ID, body ID |
| nat, str | Decimal natural string or literal string |
| proj | Type name, field index, structure ID |
| mdata | Wrapped expression ID |

Level nodes are zero without fields, succ with one level ID, max or imax
with two level IDs, or param or mvar with a name. The scanner interns
expressions using Lean structural equality, including binder names and
annotations. Metadata wrappers are retained without their annotation payloads.
The report also records declaration groups, safety, partiality, assigned
implementations, reducibility hints, constructor order and field counts,
inductive shape and recursor parameters.

The scanner visits each reachable constant once. It follows types, values,
theorem and opaque bodies, projections, mutual declarations, constructors,
canonical recursors and recursor reduction rules. Lean's private import level
lets a public theorem retain dependencies on private lemmas. Type and value
hashes in typeHash and valueHash are decimal strings. A missing value
has an empty valueHash. Hashes can collide and can change across Lean releases.
Use the graph for comparison. The hashes alone cannot establish equivalence.

## Limits

A kernel dependency graph alone cannot authorize deletion. A module with no
retained declarations may contribute notation, elaborators, tactics, simp
attributes, typeclass search, generated code, initializers, foreign symbols
or runtime implementations. The scanner enables extension loading, so use
trusted inputs only. It reads Lean's initialization, extern and export
registrations from the environment and IR. Compiler implementation targets
are dependencies of their particular declarations. A candidate cannot
change the set of modules carrying the recorded effects.
Preserve modules with unaccounted effects. Direct import names omit visibility,
phase and import-all flags. Preserve the original import statements when
rewriting. Rebuild and test any candidate in an isolated project with the
original toolchain. The scanner consumes compiled artifacts and cannot tell
if they predate a source edit.

## Compiler checks

The same Runtime.lean passed on Lean 4.34.1, Lean 4.37.1 and the 2026-09-21
nightly. Tests used separate object directories and one compiler per run.
Two consecutive scans per compiler produced identical JSON. Value hashes of
the same private definition differed between 4.34.1 and 4.37.1.

A separate check reversed nine roots. All three compilers produced unchanged
graphs within each compiler. Identical lambdas shared a node. Two lambdas
whose binder names differed retained distinct nodes. The output preserved
a 30-digit natural, a Unicode string, universe parameters and both reduction
rules of a mutual inductive.

The following smoke test runs in a fresh directory with the desired Lean on
PATH and the absolute path to Runtime.lean in RUNTIME.

```sh
set -eu
export LEAN_PATH="$PWD"
cat > Public.lean <<'LEAN'
module
namespace Demo
private def aux : Nat := 3
public def id : Nat := aux
public opaque hidden : Nat := aux
public axiom proofOnly : True
public theorem valid : True := proofOnly
public def dead : Nat := 19
mutual
  public inductive Mut where
    | zero
    | succ (v : More)
  public inductive More where
    | next (v : Mut)
end
end Demo
LEAN
cat > Users.lean <<'LEAN'
import Public
namespace Demo
def proofUse := hidden
end Demo
LEAN
lean -o Public.olean Public.lean
lean -o Users.olean Users.lean
lean --run "$RUNTIME" Users Demo.id Demo.valid Demo.proofUse Demo.Mut > full.json
if lean --run "$RUNTIME" Users Demo.id Demo.noSuch > missing.json 2>missing.log
then exit 1
fi
test ! -s missing.json
grep -q 'Unknown declaration Demo.noSuch' missing.log
python3 - <<'PY'
import json
with open("full.json") as f:
    report = json.load(f)
rows = {row["name"]: row for row in report["declarations"]}
assert len(rows) == len(report["declarations"])
assert set(report["direct"]) == set(report["imports"])
assert report["direct"]["Users"].count("Public") == 1
exprs = report["expressions"]
assert all(0 <= r["typeId"] < len(exprs) for r in rows.values())
assert rows["Demo.proofOnly"]["valueId"] is None
assert len(rows["Demo.Mut.rec"]["rules"]) == 2
assert all(0 <= r["rhsId"] < len(exprs) for r in rows["Demo.Mut.rec"]["rules"])
assert "Demo.dead" not in rows
assert rows["Demo.proofUse"]["module"] == "Users"
assert rows["Demo.proofOnly"]["kind"] == "axiom"
for name in ("Demo.valid", "Demo.hidden", "Demo.id"):
    assert rows[name]["valueHash"]
assert any(n.startswith("_private.") and n.endswith("Demo.aux") for n in rows)
assert {"Demo.Mut", "Demo.More", "Demo.Mut.zero", "Demo.Mut.succ",
        "Demo.More.next", "Demo.Mut.rec", "Demo.More.rec"} <= rows.keys()
PY
```

