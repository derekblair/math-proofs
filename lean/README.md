# Lean formalizations

This directory contains Lean formalizations of results in this repository.
They are organized in a single library grouped by mathematical discipline (`Mathproofs.NumberTheory`, `Mathproofs.Combinatorics`, `Mathproofs.Topology`, `Mathproofs.Dynamics`), so we recommend compiling small portions at a time when iterating.

See the [Comparator README](ComparatorChallenges/README.md) for more information about how to verify exported theorem statements against trusted challenge files, [`docs/`](docs/) for per-family formalization scope documents, and [`formalization.yaml`](formalization.yaml) for the machine-readable catalogue.

For PR #182 the [proof map](docs/dyadic-rank.md) covers Sections 1–657. [Tranche 118](../VERIFY-182.md#tranche-118-on-nibbles) proves that the [recursive selector](MathProofs/DyadicRank/StoredFastLoopMergeRank.lean) returns a row basis and its peak equals the panel rank. [Replaying the saved pivots](MathProofs/DyadicRank/StoredFastLoopFactor.lean) expresses every source row in that basis. Lean also bounds the [sorted-pass addresses](MathProofs/DyadicRank/StoredFastLoopAddresses.lean) and the [doubled grid](MathProofs/DyadicRank/StoredFastLoopDouble.lean). Generating the packed program and proving unrestricted bit time remain open. The [scoped audit](../VERIFY-182.md#tranche-118-evidence) covered 9,290 declarations in 258 modules. Kernel replay passed all 5,581 theorems in scope. [Tranche 112](../VERIFY-182.md#tranche-112-on-nibbles) remains the last full run.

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
