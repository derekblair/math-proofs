# Lean formalizations

This directory contains Lean formalizations of results in this repository.
They are organized in a single library grouped by mathematical discipline (`Mathproofs.NumberTheory`, `Mathproofs.Combinatorics`, `Mathproofs.Topology`, `Mathproofs.Dynamics`), so we recommend compiling small portions at a time when iterating.

See the [Comparator README](ComparatorChallenges/README.md) for more information about how to verify exported theorem statements against trusted challenge files, [`docs/`](docs/) for per-family formalization scope documents, and [`formalization.yaml`](formalization.yaml) for the machine-readable catalogue.

The [numbered URM proof map](docs/general-urm-treewidth.md) covers a research dossier outside the default Lake targets. The [verification record](../VERIFY-197.md) covers 247 local modules through `Shape.Fold.treewidth_histogram`. On valid inputs with graph-edge requirements, Lean proves infeasibility or the exact signed optimum and the number of uniquely restricted optima of each size. One graph reader constructs a path in file order. Another finds exact treewidth by exhaustive search and uses a serialized stack to process joins. A separate 215-module check covers the [separator plan](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPlan.lean) of width at most $4(t+1)$, simple-graph conditions and least-vacant slot assignment. Physical passes build the incident dictionary, query the endpoint columns and symmetrize the tables. The [cut passes](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReply.lean) route a terminal prefix, build the unit-arc network, run a bounded residual search and recover the exact deletion and side bits. The [complete separator call](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSeparate.lean) charges preparation, each search, resumption, recovery and cleanup. The [first call from packet bits](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFirst.lean) builds the dictionary and starts at guess one. The [child writer](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphChildren.lean) produces both counted dictionaries. The [bag machine](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPlanner.lean) reloads pending right children and retries after failed guesses. Its final frames [recover the numbered plan](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphUnpack.lean) at list level. The [grouping machine](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphAllocate.lean) assigns every occurrence to its first covering bag and restores the packet stacks while clearing the root backup, guess and bag frames. The [trimmer](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphTrimmed.lean) writes a preorder file whose leaves permute the original row indices. The [local allocator](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOccupy.lean) reserves inherited slots and assigns the least free slots. A [writer](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphWrite.lean) consumes five field stacks to produce the numbered preorder. The [traversal](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRouted.lean) supplies these fields from the trimmed addresses. The [packet machine](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPacketReply.lean) runs both operand readers and emits a presence flag and a fixed-width reply. [Bounded typed rules](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOrdinal.lean) can be compiled by list position. The [width-independent controller](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphResponse.lean) charges gate setup, command decoding and [first-hit insertion](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSplice.lean). A [single program](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphDecision.lean) decides ordinary matching feasibility under both masks. [Comparing two choices](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphRival.lean) tests equality of degrees at drops. An [exhaustive reference](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphReference.lean) computes the signed optimum for the record criterion. A [pending stack](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPending.lean) implements both descriptor traversals with [bounds at job boundaries](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphPendingSpace.lean). On simple packets a [signed solver](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphSignedPlan.lean) agrees with the reference at all widths, using doubly exponentially many keys in the slot count. The [compact keys](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphCompactBounds.lean) use $b+2^b$ bits for $b$ slots and fit the controller through nine slots. The [signed controller](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphFinePacket.lean) measures the sign position and compares on a hit. Separate passes [form edit flags](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphBatchFlags.lean) and [bound normalization and arithmetic](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphOfferBudget.lean) on supplied tapes. The [numbered forest rows](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestKey.lean) and [rank assignments](../research/reports/2026-11-29-general-urm-treewidth/URMPostorderGraphForestPins.lean) fit the controller at all widths. Routing, full proposal costs and the sharper forest recurrence remain open.

## Building the Lean library

The Lean toolchain (`leanprover/lean4:v4.35.0`) and Mathlib revision (`56a005855ea17e0b0958f73ec801ae140b0a1679`) are pinned by `lean-toolchain`, `lakefile.lean`, and `lake-manifest.json`. From `lean/`:

```sh
lake exe cache get
lake build
```

To build a single discipline library or individual module:

```sh
lake build Mathproofs.NumberTheory
lake build Mathproofs.Combinatorics
lake build Mathproofs.Topology
lake build Mathproofs.Dynamics
lake build Mathproofs.NumberTheory.ESIdentity
```

The library root imports the finite witnesses, the nine-row Sidon census, the graph extremality bridge, and all covering/CRT modules, so they are included in the full build. The Sidon census (`Mathproofs.Combinatorics.SidonSat184Census`) uses kernel computation and can take several minutes and substantial memory on its first build. Axiom dependencies can be inspected in a scratch file importing `Mathproofs` with `#print axioms <declaration>`, and environment integrity can be checked with `lake env leanchecker`.

Default `lake build` compiles **97** default-target `.olean` modules (`Mathproofs` 79, `MathProofs` 12, `SeamC` 5, `Main` 1) with `0` `sorry` warnings and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). Independent `Lean.collectAxioms` auditing across all **114** built `.olean` modules (the 97 default-target modules plus the 17 non-default `ComparatorChallenges` modules) confirmed `0` custom axioms and `0` disallowed violations across all 97 default-target modules, and strictly the `39` deliberate `sorryAx` placeholders in `ComparatorChallenges`. Of the **13** `*Statement.lean` files under `lean/`, **11** are unbuilt `MathProofs/SeamB/*/Statement.lean` problem-statement stubs excluded from default `lake build` (`70` pre-existing `sorry`s) and **2** are built, sorry-free `SeamC/*/Statement.lean` modules (`SeamC/A363166/Statement.lean`, `SeamC/A385590/Statement.lean`). When running `lake env leanchecker` on large full-`import Mathlib` subtrees, invoke it in small module chunks rather than one whole-tree call to bound peak memory.

## Building the LaTeX manuscripts

The October 23–24, 2026 corrections updated `../overview.tex` and the ES identity, ES barrier, `r47-sat184`, sieve-inverse, and absorption-forcing manuscript sources. Their committed PDFs remain historical pre-correction artifacts pending regeneration with an existing TeX installation.

With a XeLaTeX/LuaLaTeX installation providing `fontspec`, `unicode-math`, `fancyhdr`, `lastpage`, `ragged2e`, `needspace`, `booktabs`, and TeX Gyre Pagella fonts, rebuild the overview from the repository root:

```sh
latexmk -xelatex -interaction=nonstopmode overview.tex
```

Use each manuscript's `../preprints/<slug>/README.md` for its build commands and supersession or rebuild notes. The `r47-sat184` manuscript includes `build/strip.inc`, reproduced by `python3 verify_witness.py --write-strip` from `../preprints/r47-sat184-October-7-2026/build/`.

## Technical note: mmap

Compiling the entire library may fail if Linux's `vm.max_map_count` is too low.
One workaround is to build Lean with the CMake option `-DMMAP=OFF`; it may also be necessary to set the environment variable `GLIBC_TUNABLES` to `glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1` when running Lean or Lake.
