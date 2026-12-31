# Lean dependency tools compared

Reviewed December 2026. The question is whether a smaller **source tree** can
reproduce specified declarations, including proof bodies, with one project's
own compiler. For general import cleanup start with Lake. For large batches
of dead modules start with lean-prune-tools. Use this slicer when an individual
definition or proof is the unit to preserve.

## Closest alternatives

| Tool | Unit and evidence | Decision for Lean Shaker |
| --- | --- | --- |
| [lean-prune-tools](https://github.com/Visio-Vanitas/lean-prune-tools/tree/a694df355bd35c3fe4c03363df04bc904a71d767/olean-prune) | Reads public and private objects, computes a deletion set, splices public imports and partitions patches. Proves graph invariants. Augments the graph with [source identifier and scope analysis](https://github.com/Visio-Vanitas/lean-prune-tools/blob/a694df355bd35c3fe4c03363df04bc904a71d767/olean-prune/closeD.py). | Its closure and reachability obligations make good independent checks. The proofs assume the supplied edge relation. Our parser and elaborator associate whole commands with generated declarations, then we rebuild the selected tree. |
| [Lake shake](https://github.com/leanprover/lean4/blob/ca39d2bc730f0382e4897ce314b93a4f168ff15e/src/lake/Lake/CLI/Shake.lean#L252-L292) | Calculates module needs for all declarations, with public, private and meta distinctions, recorded elaboration uses and indirect uses. | We reuse Lean's `getExtraModUses` during repair. Lake has richer treatment of indirect uses. We retain complex import forms and use checked rebuilds. Removing an entire declaration can remove the last need for a module. |
| [leagent](https://github.com/leanprover/leagent/blob/87dc16bef0cda8ad1c973a5146510a3e6f1bfda9/docs/single-decl-extraction.md) | Separates dependencies of statements and proofs. [Tests](https://github.com/leanprover/leagent/blob/87dc16bef0cda8ad1c973a5146510a3e6f1bfda9/lean-extract/DeclClosureTests.lean) check ordering, cycles and exclusions. Its task assembly can replace the selected proof with a hole. | Reuse Lean's constant traversal. Account for generated declarations as a group. The original proof body must survive our comparison. Use leagent for training tasks and its separate dependency reports. |
| [lean-import-minimizer](https://github.com/felixpernegger/lean-import-minimizer/tree/cfaedd8bfbfea9f84e3215ad60a1655ed425d863) | Tries import removals, compiles affected clients, restores dependencies and searches for smaller imports. The compiler can accept a different proof. | Rebuild only affected modules during repairs. Compare reachable term structure as an extra acceptance condition. Our scope ends at the entry module. Its reverse-client checks cover a different risk. |
| [lean-minimizer](https://github.com/kim-em/lean-minimizer/tree/9b13db30896087d6fd09516d01487fa663715009) | Delta debugging for a reproducer, including comparisons between two toolchains. Some passes can replace bodies with `sorry`. | Keep the predicate explicit. A smaller reproducer and a reusable proof library have different acceptance criteria. |
| **Lean Shaker** | Starts at selected constants. Replays focused source files, cuts complete parser spans, rebuilds a private candidate and compares reachable declarations, term DAGs, universe levels, recursive rules and compiler attributes. | Use when preserving the actual selected terms matters. This is per-run validation. It does not establish equivalence of native behavior, arbitrary clients, plugins or all environment extensions. |

## Useful components

| Project | Reusable idea | Boundary |
| --- | --- | --- |
| [ImportGraph](https://leanprover-community.github.io/mathlib4_docs/ImportGraph/Tools/MinImports.html) | Visualize imports and query the imports a declaration needs. | Documents limits for transient commands, attributes and meta IR. |
| [lean4export](https://github.com/leanprover/lean4export) | Export shared expression graphs for independent tools. Integrated upstream from 4.35. | Exported terms alone cannot recover syntax and elaboration state. Our matrix also includes 4.34.1. |
| [lean-metrics](https://github.com/AxiomMath/lean-metrics/tree/de2ba455646676cab867135369505df5366fd009) | Combine parser, environment and Lake evidence and report declaration and import metrics. | Use to measure a change. A smaller graph is insufficient evidence of preservation. |
| [result-graph](https://github.com/PierreSenellart/result-graph) | Draw dependency graphs per declaration. | Generated companions are normally hidden for readability. They can matter during slicing. |
| [lean-cut](https://github.com/DanielSwift1992/lean-cut/tree/cbbba2eeafe80960b55b17772abc1b7aedf6fe66) | Audit trust assumptions, runtime escapes and unused hypotheses. | An audit finding still needs an edit and replay. |
| [lean-linter](https://github.com/keithadler/lean-linter/tree/8678312c81dc50003deb2ecefa9f8afee2619891) | Detect unused private code and redundant declarations. | Project-wide linting has no selected-root preservation contract. |
| [lean_dag_one](https://github.com/b1uerar/lean_dag_one) | Trace local dependencies through generated helpers to holes. | Its documented scope is one file on Lean 4.26.0. |

The table combines source and documentation review. The direct experiments
below cover Lake, the pruner's two Lean files, and Lean Shaker. No timing
comparison with the other projects is implied.

## Three checks against existing work

1. **Same input, different roots.** Run `python3 benchmarks/compare.py /path/to/bin/lean`.
   On nightly 2026-09-21 both tools bypassed Barrel. Lake retained Base and
   Unused because the public definition Tiny.dead needs Unused. It rebuilt
   successfully. With Tiny.checked as the only root our slice omitted
   Tiny.dead and Unused, retained Example and Base, and compared 40
   declarations. Keeping Tiny.dead is correct for Lake's job.
2. **Compatibility of the graph proofs.** At [a694df3](https://github.com/Visio-Vanitas/lean-prune-tools/blob/a694df355bd35c3fe4c03363df04bc904a71d767/olean-prune/Soundness.lean#L100-L118)
   we checked Dump.lean and Soundness.lean separately with each compiler.
   Dump compiled on all three. Soundness compiled on 4.37.1 and the nightly.
   On 4.34.1 the Boolean negation at line 109 included the equality in its
   operand. Explicitly grouping it as `(!(hasKeptDep Dep allNodes cur v)) = true`
   made the same proof compile on all three. This was a temporary compatibility
   experiment. No upstream files were changed. The proofs establish closure,
   reachability, acyclicity and partition properties for a graph. They do
   not verify extraction of the graph from Lean sources or the Python edits.
3. **Namespace resolution.** [Lake issue 12832](https://github.com/leanprover/lean4/issues/12832)
   and the [4.27 notes](https://lean-lang.org/doc/reference/latest/releases/v4.27.0/)
   describe dependencies that can be invisible in selected terms. Our tests
   exercise a failing plain open, an explicit open list and overlapping
   namespaces. A failed build can trigger a repair. A changed proof cannot
   pass by virtue of compiling.

## Design rationale

The PLDB literature search led to two independent checks.
[Necula, PLDI 2000](https://doi.org/10.1145/349299.349314) motivates translation
validation. Treat every edit plan as fallible. Accept a result only after
checking that individual translation against the compiled reference.
[Zwaan et al., OOPSLA 2022](https://doi.org/10.1145/3563303) explain how
changes to scope can invalidate name resolution. We replay Lean's elaborator
and invalidate downstream builds on edits. We do not implement their scope
graph algorithm. See also the [earlier Mathlib discussion](https://leanprover-community.github.io/archive/stream/113488-general/topic/Tree.20shaking.html).

The trusted inputs are the compiler, matching built project, source tree and
external dependencies. Keep those fixed during the run. The result is
checked only for the requested roots under that toolchain. Rebuild callers
before adopting any source changes. See [measurements](benchmarks/README.md).
