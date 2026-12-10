# Port-diff audit — forward fix of PR #220

This record was generated on bakkie in the PR #220 forward-fix session from
unchanged Lean sources at `3c746ac9fa6d8e3333ba82e6a403212740909988`.
It restores missing provenance; it is not the original submitter's port audit.

Run from the repository root:

```sh
python3 research/dossiers/strong-clique-c2k-free-general-k-lean/tools/check_port_diff.py
```

The command above assumes the repository root; an absolute script path works
from any directory. It requires Python 3.10+ and the sibling dossiers already
committed in this repository. It performs no network access, build, or writes.

## Method and coverage

The checker validates every origin's exact SHA-256, checks the inventory of all
33 `lean/KGen/**/*.lean` modules, and recomputes the **raw, unnormalized unified
diffs** below, with zero context lines. Each recorded block must match its
recomputed diff exactly. Zero context avoids storing the single-space context
lines for blank source lines; all changed lines remain verbatim.
It fails for target hash mismatches, missing origins, changed origins, missing/extra modules, malformed
or duplicate recorded blocks, and any undocumented diff. The per-target SHA-256 table also binds every split-file boundary.
No whitespace,
comments, namespace edits, declaration modifiers, or proof changes are ignored.
The code does not offer an option to silently accept current differences.
`--print-diffs` also prints the freshly computed diffs while checking them.

For split CCKP files, destination bytes are concatenated in the explicitly
listed order without stripping or inserting anything. Thus the diff displays
all new file headers, imports, namespace/section wrappers, `end` commands,
blank lines, and declaration visibility changes. The concatenation is only a
comparison device; it is not claimed to be a compilable Lean module.

The nine direct-port comparisons cover 16 distinct modules (13 CCKP43M modules
and Defs/TutteBerge/TutteBergeEasy). Two additional comparisons cover the
rewritten/generalized sharpness module against its k=3 antecedents from #214
and #217; they do **not** assert that either entire source file was copied.
The remaining 16 general-k modules are inventoried below as new development.
This distinction does not excuse undocumented changes in any covered file.

Origins were read from the following commits with `git show COMMIT:PATH` and
compared byte-for-byte against the sibling files in this checkout:

- #188: `16fdc5e096f7e113f6fc2012abe6251369236874`, corrected CCKP Lemma 4.3.
- #204: `1a12b93bb3a772478237e1d927dcb6c9d111f63f`, LD3 definitions and Tutte–Berge.
- #214: `a5d888222c6ddeb0cfe29c46ae2f65b545d5c2df`, LD7 sharpness family.
- #217: `02d4320ace3c902a76e08867b5bbeca3aa5c463a`, D6 sharpness core.

The six CCKP and three LD3 origin files also match their inherited copies at
both the #214 and #217 commits byte-for-byte. In particular, `KGen.Defs`
generalizes the inherited **LD3.Defs** file; there is no separate LD7.Defs or
D6.Defs origin. The checker uses the pinned sibling bytes, so it also works
in a shallow checkout without access to these historical commits.

## Changes recorded

- **CCKP43 → KGen.CCKP43M:** six original modules become thirteen modules in
  Lean `module` mode. Imports move to the front, become `public import`, and
  point to the split dependencies. Namespaces change to `KGen.CCKP43M`, each
  module adds `@[expose] public section` and its closing `end`, and the exact
  whitespace changes appear below. `Defs` splits into `Defs_A`/`Defs_B`;
  `Special` into `Special_A`/`Special_B`; `PathLemma` into
  `PathLemma_A`/`PathLemma_B`; `Claims44_45` into `Claims44_Helpers`/`Claim44`/
  `Claim45`; `Claim46_Main` into `Claim46_Sub1`/`Claim46_Sub2`/`Main`.
  `BipartitePath` remains one file. The old Sanity module is not ported.
- **CCKP visibility changes:** `adjTagsOnly`, `lastTwoDiff`, and
  `mk_xmPath_tagged` lose `private` in `PathLemma_A`; `claim46_subcase1` and
  `claim46_subcase2` lose `private` in their respective modules. These are
  explicitly recorded changes, not hidden by normalization.
- **KGen.Defs:** imports, namespace, module/export wrappers and documentation
  change; `IsC6Free G` becomes `IsC2kFree G k` with length `2 * k` in place
  of `6`. Both monotonicity lemmas acquire the parameter. The theorem
  `matchingNumber_le_five` becomes `matchingNumber_le_two_k_sub_one`, adding
  `hk : 3 ≤ k`, using the `2 * k - 1` bound, and applying CCKP at the supplied
  k instead of fixed k=3. Its axiom-print command is renamed too. These are
  substantive statement and proof-application changes.
- **TutteBergeEasy:** imports, namespace, module/export wrappers and closing
  whitespace change, as shown in full below.
- **TutteBerge:** the same wrapper/import changes, plus
  `private noncomputable def delGraphApexJoinEquiv` becomes
  `noncomputable def delGraphApexJoinEquiv`.
- **Sanity_HairyK versus #214:** the k=3 hairy K5 construction on
  `Fin (5 * (Δ - 3))` is generalized/reworked to hairy K(2k−1) on
  `Fin ((2 * k - 1) * (Δ + 3 - 2 * k))`. Boolean adjacency, the decidable
  instance, core/leaf cardinality and degree arguments, the cycle-exclusion
  proof, strong-clique and edge-count proofs are changed. The combined
  sharpness theorem now covers `k ≥ 3, Δ ≥ 2k−1`; theorem attainment is
  separate and requires `Δ ≥ 5k−2`. Boundary checks are k=3/Δ=13 and
  k=4/Δ=18. The empty-graph check is parameterized. LD7's F1/ExtR3-specific
  examples are not included. Every changed proof line appears in the raw diff.
- **Sanity_HairyK versus #217:** the fixed 15-vertex Prop-valued D6 graph and
  D6 predicates are replaced by the general computable Boolean construction
  and Mathlib-facing statements. The 6-degree/20-edge/core-5 calculations,
  finite-cycle injection proof and signatures differ. This is a comparison
  of related sharpness constructions, not a claim that D6 was mechanically
  copied or that its proof bodies are unchanged.

The README's earlier blanket “proofs are unchanged” wording is not an accurate
description of these changes. The full differences below, rather than that
blanket statement, are the audit record. No Lean source was edited by this fix.

## Full module inventory

| KGen module | Classification |
|---|---|
| `CCKP43M/BipartitePath.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Claim44.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Claim45.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Claim46_Sub1.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Claim46_Sub2.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Claims44_Helpers.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Defs_A.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Defs_B.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Main.lean` | direct port/generalization; exact diff below |
| `CCKP43M/PathLemma_A.lean` | direct port/generalization; exact diff below |
| `CCKP43M/PathLemma_B.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Special_A.lean` | direct port/generalization; exact diff below |
| `CCKP43M/Special_B.lean` | direct port/generalization; exact diff below |
| `CycleInterp_Main.lean` | new general-k development |
| `CycleInterp_Perm.lean` | new general-k development |
| `Defs.lean` | direct port/generalization; exact diff below |
| `HamAvg.lean` | new general-k development |
| `LargeD_Step3.lean` | new general-k development |
| `Main.lean` | new general-k development |
| `Sanity_HairyK.lean` | generalized sharpness; #214 and #217 comparisons |
| `SmallD_Bounds.lean` | new general-k development |
| `SmallD_Closure.lean` | new general-k development |
| `SmallD_Forest.lean` | new general-k development |
| `SmallD_PermLift.lean` | new general-k development |
| `SmallD_Realize.lean` | new general-k development |
| `SmallD_Refute.lean` | new general-k development |
| `SmallD_T0Bounds.lean` | new general-k development |
| `Stability.lean` | new general-k development |
| `StabilityUnique.lean` | new general-k development |
| `Step5Bipartite.lean` | new general-k development |
| `TutteBerge.lean` | direct port/generalization; exact diff below |
| `TutteBergeEasy.lean` | direct port/generalization; exact diff below |
| `UnifiedAccounting.lean` | new general-k development |

`Main`, `LargeD_Step3`, `UnifiedAccounting`, `Step5Bipartite`, the Hamiltonian
weight/cycle modules, the SmallD modules, and the stability/uniqueness modules
are the new general-k development. The #214/#217 case-specific LD7/D6 upper-bound
and SAT files are not imported or copied into KGen. This inventory is not a
claim that the new mathematical ideas lack antecedents; it defines the file
port check's scope. All imports remain local KGen or Mathlib imports.

## Exact target file boundaries

The following machine-checked table binds each covered target independently.
Together with the raw diffs, it prevents undocumented movement of bytes between
split files even when their concatenated bytes would remain unchanged. The
checker requires exactly these 17 unique target rows and verifies every digest.
These values were computed from this checkout and byte-checked against the
reviewed source commit `3c746ac9fa6d8e3333ba82e6a403212740909988`.

<!-- TARGET-SHA256-BEGIN -->
| KGen file | SHA-256 |
|---|---|
| `CCKP43M/BipartitePath.lean` | `c0a4c005d101e8560bb5cb29f122f3c9fdaf1e60e27087b1fbcf2e05a541720f` |
| `CCKP43M/Claim44.lean` | `c2a5629c5fe9969ff34884953a5c3900d250eca829d9e0fc608cc2da5d29554e` |
| `CCKP43M/Claim45.lean` | `cac206f1b36ccafa1a172dbcc75970bafb9fe6a830c3a14f5de4af516246c102` |
| `CCKP43M/Claim46_Sub1.lean` | `e850eaceb9f057f044b473c6d02bc3b34fa0e7c192cee7dc64a45d2626a2b546` |
| `CCKP43M/Claim46_Sub2.lean` | `1b05634949a2851dfe39a07118e53b21cf78257bb26d11e604ea048052033861` |
| `CCKP43M/Claims44_Helpers.lean` | `0009a6ab720a3d6b8c24270b91f54b18da9a6113041107e362118ccae0f9634c` |
| `CCKP43M/Defs_A.lean` | `0bd64cc833f38f3b95b6137d59963f373b9d2e4fb1f03f9722a82c8416c0ff16` |
| `CCKP43M/Defs_B.lean` | `80ef1cc34858b5057b330c7d47c4596d1e6bc83554332c5b561291152bb9a912` |
| `CCKP43M/Main.lean` | `33a2a04334ce78be1187ee0aa6aa38ad9b46abe5ee0ea662e08d53df694c2d34` |
| `CCKP43M/PathLemma_A.lean` | `10b7ef96911c4d63a5ed14a7fa94bd97cba896edc5e115594c0b5250fd645602` |
| `CCKP43M/PathLemma_B.lean` | `0ddd941c76a665675fdd17ad7f167d5da10205758af7be0b574b4a1744558949` |
| `CCKP43M/Special_A.lean` | `d7d33e353d171fbaa23e5354137796afd35cb07140fff2aae976bec5be631559` |
| `CCKP43M/Special_B.lean` | `093412c9af741178ac75d5164f2682428a073c1538006f1baa5c28a15cc88493` |
| `Defs.lean` | `a3aec9bba4a39de852990da1be495556c02f8000b39e169e6ada552346c98435` |
| `Sanity_HairyK.lean` | `273b9713cc3a1062766044b773891d9fe8bc81a73fcd4f43b822353488fbc87d` |
| `TutteBerge.lean` | `c535ff04ebcad3b165c20c0ddd88bd43cf03eb2ac4f10b3537079ecafc9ed136` |
| `TutteBergeEasy.lean` | `27b20f898c29263665b31ce77e49183b154bd7aeeab757fbd1264a6ea44dfc2d` |
<!-- TARGET-SHA256-END -->

## Exact origin pins and raw diffs

### cckp-defs

Origin: `research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Defs.lean` at `16fdc5e096f7e113f6fc2012abe6251369236874`.

Origin SHA-256: `89be60916a0a4142e19f9d141c19a6d434d97cb2020d89881a3bb980eed2631c`.

Destination order: `lean/KGen/CCKP43M/Defs_A.lean`, `lean/KGen/CCKP43M/Defs_B.lean`.

<!-- PORT-DIFF-BEGIN cckp-defs -->
```diff
--- 16fdc5e096f7e113f6fc2012abe6251369236874:research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Defs.lean
+++ lean/KGen/CCKP43M/Defs_A.lean + lean/KGen/CCKP43M/Defs_B.lean
@@ -0,0 +1,12 @@
+module
+
+public import Mathlib.Combinatorics.SimpleGraph.Basic
+public import Mathlib.Combinatorics.SimpleGraph.LineGraph
+public import Mathlib.Combinatorics.SimpleGraph.Metric
+public import Mathlib.Combinatorics.SimpleGraph.Paths
+public import Mathlib.Combinatorics.SimpleGraph.Matching
+public import Mathlib.Data.Sym.Sym2
+public import Mathlib.Data.Finset.Card
+public import Mathlib.Data.Fintype.Card
+public import Mathlib.Data.List.Chain
+
@@ -8,11 +20 @@
-import Mathlib.Combinatorics.SimpleGraph.Basic
-import Mathlib.Combinatorics.SimpleGraph.LineGraph
-import Mathlib.Combinatorics.SimpleGraph.Metric
-import Mathlib.Combinatorics.SimpleGraph.Paths
-import Mathlib.Combinatorics.SimpleGraph.Matching
-import Mathlib.Data.Sym.Sym2
-import Mathlib.Data.Finset.Card
-import Mathlib.Data.Fintype.Card
-import Mathlib.Data.List.Chain
-
-namespace CCKP43
+namespace KGen.CCKP43M
@@ -21,0 +24,2 @@
+
+@[expose] public section
@@ -291,0 +296,15 @@
+
+
+end
+
+end KGen.CCKP43M
+module
+
+public import KGen.CCKP43M.Defs_A
+
+namespace KGen.CCKP43M
+
+open scoped Classical
+open SimpleGraph
+
+@[expose] public section
@@ -549 +568,4 @@
-end CCKP43
+
+end
+
+end KGen.CCKP43M
```
<!-- PORT-DIFF-END cckp-defs -->

### cckp-special

Origin: `research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Special.lean` at `16fdc5e096f7e113f6fc2012abe6251369236874`.

Origin SHA-256: `458aec9d157c49de11fc1800a2a8513da7cc37a405d2b7ebfc8e1ea33f63eda8`.

Destination order: `lean/KGen/CCKP43M/Special_A.lean`, `lean/KGen/CCKP43M/Special_B.lean`.

<!-- PORT-DIFF-BEGIN cckp-special -->
```diff
--- 16fdc5e096f7e113f6fc2012abe6251369236874:research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Special.lean
+++ lean/KGen/CCKP43M/Special_A.lean + lean/KGen/CCKP43M/Special_B.lean
@@ -0,0 +1,4 @@
+module
+
+public import KGen.CCKP43M.Defs_B
+
@@ -8,3 +12 @@
-import CCKP43.Defs
-
-namespace CCKP43
+namespace KGen.CCKP43M
@@ -13,0 +16,2 @@
+
+@[expose] public section
@@ -387,0 +392,13 @@
+
+end
+end KGen.CCKP43M
+module
+
+public import KGen.CCKP43M.Special_A
+
+namespace KGen.CCKP43M
+
+open scoped Classical
+open SimpleGraph
+
+@[expose] public section
@@ -656 +673,4 @@
-end CCKP43
+
+end
+
+end KGen.CCKP43M
```
<!-- PORT-DIFF-END cckp-special -->

### cckp-bipartite

Origin: `research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/BipartitePath.lean` at `16fdc5e096f7e113f6fc2012abe6251369236874`.

Origin SHA-256: `bbc14f3c876732c11bbec8cd6fcb393c718907098e0980720cb2f748fb597ae9`.

Destination order: `lean/KGen/CCKP43M/BipartitePath.lean`.

<!-- PORT-DIFF-BEGIN cckp-bipartite -->
```diff
--- 16fdc5e096f7e113f6fc2012abe6251369236874:research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/BipartitePath.lean
+++ lean/KGen/CCKP43M/BipartitePath.lean
@@ -0,0 +1,4 @@
+module
+
+public import KGen.CCKP43M.Defs_B
+
@@ -7,3 +11 @@
-import CCKP43.Defs
-
-namespace CCKP43
+namespace KGen.CCKP43M
@@ -12,0 +15,2 @@
+
+@[expose] public section
@@ -290 +294,4 @@
-end CCKP43
+
+end
+
+end KGen.CCKP43M
```
<!-- PORT-DIFF-END cckp-bipartite -->

### cckp-path

Origin: `research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/PathLemma.lean` at `16fdc5e096f7e113f6fc2012abe6251369236874`.

Origin SHA-256: `b2f45aa84277ca812af481d7a1f4c705b032039dc8c4b65c9285cbaec0d31306`.

Destination order: `lean/KGen/CCKP43M/PathLemma_A.lean`, `lean/KGen/CCKP43M/PathLemma_B.lean`.

<!-- PORT-DIFF-BEGIN cckp-path -->
```diff
--- 16fdc5e096f7e113f6fc2012abe6251369236874:research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/PathLemma.lean
+++ lean/KGen/CCKP43M/PathLemma_A.lean + lean/KGen/CCKP43M/PathLemma_B.lean
@@ -0,0 +1,4 @@
+module
+
+public import KGen.CCKP43M.Special_B
+
@@ -8,3 +12 @@
-import CCKP43.Special
-
-namespace CCKP43
+namespace KGen.CCKP43M
@@ -13,0 +16,2 @@
+
+@[expose] public section
@@ -47 +51 @@
-private def adjTagsOnly : List ℕ → Bool
+def adjTagsOnly : List ℕ → Bool
@@ -52 +56 @@
-private def lastTwoDiff : List ℕ → Bool
+def lastTwoDiff : List ℕ → Bool
@@ -179 +183 @@
-private lemma mk_xmPath_tagged {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
+lemma mk_xmPath_tagged {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
@@ -367,0 +372,15 @@
+
+
+end
+
+end KGen.CCKP43M
+module
+
+public import KGen.CCKP43M.PathLemma_A
+
+namespace KGen.CCKP43M
+
+open scoped Classical
+open SimpleGraph
+
+@[expose] public section
@@ -746 +765,4 @@
-end CCKP43
+
+end
+
+end KGen.CCKP43M
```
<!-- PORT-DIFF-END cckp-path -->

### cckp-claims44-45

Origin: `research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claims44_45.lean` at `16fdc5e096f7e113f6fc2012abe6251369236874`.

Origin SHA-256: `8e82f386f13257ea8fd662db04f50750ab9843c0afd3d77d314d9df708c625e4`.

Destination order: `lean/KGen/CCKP43M/Claims44_Helpers.lean`, `lean/KGen/CCKP43M/Claim44.lean`, `lean/KGen/CCKP43M/Claim45.lean`.

<!-- PORT-DIFF-BEGIN cckp-claims44-45 -->
```diff
--- 16fdc5e096f7e113f6fc2012abe6251369236874:research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claims44_45.lean
+++ lean/KGen/CCKP43M/Claims44_Helpers.lean + lean/KGen/CCKP43M/Claim44.lean + lean/KGen/CCKP43M/Claim45.lean
@@ -0,0 +1,4 @@
+module
+
+public import KGen.CCKP43M.PathLemma_B
+
@@ -8,3 +12 @@
-import CCKP43.PathLemma
-
-namespace CCKP43
+namespace KGen.CCKP43M
@@ -13,0 +16,2 @@
+
+@[expose] public section
@@ -241,0 +246,15 @@
+
+
+end
+
+end KGen.CCKP43M
+module
+
+public import KGen.CCKP43M.Claims44_Helpers
+
+namespace KGen.CCKP43M
+
+open scoped Classical
+open SimpleGraph
+
+@[expose] public section
@@ -607,0 +627,15 @@
+
+end
+
+end KGen.CCKP43M
+module
+
+public import KGen.CCKP43M.Claim44
+
+namespace KGen.CCKP43M
+
+open scoped Classical
+open SimpleGraph
+
+@[expose] public section
+
@@ -838 +872,4 @@
-end CCKP43
+
+end
+
+end KGen.CCKP43M
```
<!-- PORT-DIFF-END cckp-claims44-45 -->

### cckp-claim46

Origin: `research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claim46_Main.lean` at `16fdc5e096f7e113f6fc2012abe6251369236874`.

Origin SHA-256: `7f8108c55bb7ef48d360130a47fded7ce31f0960d09fbba3a75b7446522ed96c`.

Destination order: `lean/KGen/CCKP43M/Claim46_Sub1.lean`, `lean/KGen/CCKP43M/Claim46_Sub2.lean`, `lean/KGen/CCKP43M/Main.lean`.

<!-- PORT-DIFF-BEGIN cckp-claim46 -->
```diff
--- 16fdc5e096f7e113f6fc2012abe6251369236874:research/dossiers/strong-clique-cckp-lemma43-lean/lean/CCKP43/Claim46_Main.lean
+++ lean/KGen/CCKP43M/Claim46_Sub1.lean + lean/KGen/CCKP43M/Claim46_Sub2.lean + lean/KGen/CCKP43M/Main.lean
@@ -0,0 +1,4 @@
+module
+
+public import KGen.CCKP43M.Claim45
+
@@ -9,4 +13 @@
-import CCKP43.Claims44_45
-import CCKP43.BipartitePath
-
-namespace CCKP43
+namespace KGen.CCKP43M
@@ -16,0 +18,2 @@
+@[expose] public section
+
@@ -20 +23 @@
-private lemma claim46_subcase1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
+lemma claim46_subcase1 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
@@ -175,0 +179,15 @@
+
+end
+
+end KGen.CCKP43M
+module
+
+public import KGen.CCKP43M.Claim45
+
+namespace KGen.CCKP43M
+
+open scoped Classical
+open SimpleGraph
+
+@[expose] public section
+
@@ -301 +319 @@
-private lemma claim46_subcase2 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
+lemma claim46_subcase2 {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
@@ -445,0 +464,17 @@
+
+end
+
+end KGen.CCKP43M
+module
+
+public import KGen.CCKP43M.Claim46_Sub1
+public import KGen.CCKP43M.Claim46_Sub2
+public import KGen.CCKP43M.BipartitePath
+
+namespace KGen.CCKP43M
+
+open scoped Classical
+open SimpleGraph
+
+@[expose] public section
+
@@ -735 +770,4 @@
-end CCKP43
+
+end
+
+end KGen.CCKP43M
```
<!-- PORT-DIFF-END cckp-claim46 -->

### kgen-defs

Origin: `research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/Defs.lean` at `1a12b93bb3a772478237e1d927dcb6c9d111f63f`.

Origin SHA-256: `99c39cec3f4980e93eca2eb9636024ab1a7d707e94ebb95cd375d1d23f9037b1`.

Destination order: `lean/KGen/Defs.lean`.

<!-- PORT-DIFF-BEGIN kgen-defs -->
```diff
--- 1a12b93bb3a772478237e1d927dcb6c9d111f63f:research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/Defs.lean
+++ lean/KGen/Defs.lean
@@ -0,0 +1,7 @@
+module
+
+public import KGen.CCKP43M.Main
+public import Mathlib.Combinatorics.SimpleGraph.Finite
+public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
+public import Mathlib.Combinatorics.SimpleGraph.Paths
+
@@ -2,2 +9,2 @@
-  `LD3/Defs.lean`: Core definitions and Step 1 (`μ(H) ≤ 5` via verified CCKP43):
-  - `IsC6Free`, subgraph and embedding monotonicity
+  `KGen/Defs.lean`: Core definitions and Step 1 (`μ(H) ≤ 2 * k - 1` via verified CCKP43M):
+  - `IsC2kFree`, subgraph and embedding monotonicity
@@ -7 +14 @@
-  - `matchingNumber_le_five` (Step 1 via `CCKP43.cckp_lemma43_card_le` at `k = 3`)
+  - `matchingNumber_le_two_k_sub_one` (Step 1 via `KGen.CCKP43M.cckp_lemma43_card_le` for `3 ≤ k`)
@@ -10,7 +17 @@
-import CCKP43.Defs
-import CCKP43.Claim46_Main
-import Mathlib.Combinatorics.SimpleGraph.Finite
-import Mathlib.Combinatorics.SimpleGraph.DegreeSum
-import Mathlib.Combinatorics.SimpleGraph.Paths
-
-namespace LD3
+namespace KGen
@@ -19 +20 @@
-open SimpleGraph CCKP43
+open SimpleGraph KGen.CCKP43M
@@ -21,3 +22 @@
-/-- `C₆`-freeness in pure Mathlib `Walk.IsCycle` terms. -/
-def IsC6Free {V : Type*} (G : SimpleGraph V) : Prop :=
-  ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 6
+@[expose] public section
@@ -25,2 +24,6 @@
-lemma isC6Free_of_le {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) (hG : IsC6Free G) :
-    IsC6Free H := by
+/-- `C_{2k}`-freeness in pure Mathlib `Walk.IsCycle` terms. -/
+def IsC2kFree {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
+  ¬ ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k
+
+lemma isC2kFree_of_le {V : Type*} {H G : SimpleGraph V} {k : ℕ} (hle : H ≤ G)
+    (hG : IsC2kFree G k) : IsC2kFree H k := by
@@ -30,2 +33,2 @@
-lemma isC6Free_of_embedding {V W : Type*} {F : SimpleGraph W} {G : SimpleGraph V}
-    (f : F ↪g G) (hG : IsC6Free G) : IsC6Free F := by
+lemma isC2kFree_of_embedding {V W : Type*} {F : SimpleGraph W} {G : SimpleGraph V} {k : ℕ}
+    (f : F ↪g G) (hG : IsC2kFree G k) : IsC2kFree F k := by
@@ -145,4 +148,5 @@
-/-- **Step 1 (`PROOF_1A.md` Lemma 2.1):** via verified `CCKP43.cckp_lemma43_card_le` at `k = 3`. -/
-theorem matchingNumber_le_five {V : Type*} [Fintype V] (G : SimpleGraph V)
-    (hC6 : IsC6Free G) (S : Finset (Sym2 V)) (hS : IsStrongCliqueSet G S) :
-    matchingNumber (edgeInducedGraph G S hS.1) ≤ 5 := by
+/-- **Step 1 (`PROOF_A1.md` Lemma 2.1):** via verified `KGen.CCKP43M.cckp_lemma43_card_le` for all `k ≥ 3`. -/
+theorem matchingNumber_le_two_k_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
+    {k : ℕ} (hk : 3 ≤ k) (hC2k : IsC2kFree G k) (S : Finset (Sym2 V))
+    (hS : IsStrongCliqueSet G S) :
+    matchingNumber (edgeInducedGraph G S hS.1) ≤ 2 * k - 1 := by
@@ -157 +161 @@
-  have hle := cckp_lemma43_card_le G (k := 3) (by omega) hC6 S M hS hMS hMG
+  have hle := cckp_lemma43_card_le G hk hC2k S M hS hMS hMG
@@ -160 +164 @@
-#print axioms matchingNumber_le_five
+#print axioms matchingNumber_le_two_k_sub_one
@@ -162 +166,3 @@
-end LD3
+end
+
+end KGen
```
<!-- PORT-DIFF-END kgen-defs -->

### tutte-berge-easy

Origin: `research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/TutteBergeEasy.lean` at `1a12b93bb3a772478237e1d927dcb6c9d111f63f`.

Origin SHA-256: `41d91cd3e6c9f17c9ca21a7066cc6d497e0d28a4018cf4559bc53ef97ef411a1`.

Destination order: `lean/KGen/TutteBergeEasy.lean`.

<!-- PORT-DIFF-BEGIN tutte-berge-easy -->
```diff
--- 1a12b93bb3a772478237e1d927dcb6c9d111f63f:research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/TutteBergeEasy.lean
+++ lean/KGen/TutteBergeEasy.lean
@@ -0,0 +1,7 @@
+module
+
+public import KGen.Defs
+public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
+public import Mathlib.Combinatorics.SimpleGraph.Subgraph
+public import Mathlib.Data.Set.Card
+
@@ -7,6 +14 @@
-import LD3.Defs
-import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
-import Mathlib.Combinatorics.SimpleGraph.Subgraph
-import Mathlib.Data.Set.Card
-
-namespace LD3
+namespace KGen
@@ -15 +17,3 @@
-open SimpleGraph CCKP43
+open SimpleGraph KGen.CCKP43M
+
+@[expose] public section
@@ -301 +305,4 @@
-end LD3
+
+end
+
+end KGen
```
<!-- PORT-DIFF-END tutte-berge-easy -->

### tutte-berge

Origin: `research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/TutteBerge.lean` at `1a12b93bb3a772478237e1d927dcb6c9d111f63f`.

Origin SHA-256: `b34494ddc5b250b0ba039740ed30b90453ca0d8db696aeb0a5512167c7c38180`.

Destination order: `lean/KGen/TutteBerge.lean`.

<!-- PORT-DIFF-BEGIN tutte-berge -->
```diff
--- 1a12b93bb3a772478237e1d927dcb6c9d111f63f:research/dossiers/strong-clique-c6-free-large-delta-k3-lean/lean/LD3/TutteBerge.lean
+++ lean/KGen/TutteBerge.lean
@@ -0,0 +1,6 @@
+module
+
+public import KGen.TutteBergeEasy
+public import Mathlib.Combinatorics.SimpleGraph.Tutte
+public import Mathlib.Data.Fintype.Sum
+
@@ -6,5 +12 @@
-import LD3.TutteBergeEasy
-import Mathlib.Combinatorics.SimpleGraph.Tutte
-import Mathlib.Data.Fintype.Sum
-
-namespace LD3
+namespace KGen
@@ -13 +15,3 @@
-open SimpleGraph CCKP43
+open SimpleGraph KGen.CCKP43M
+
+@[expose] public section
@@ -192 +196 @@
-private noncomputable def delGraphApexJoinEquiv {V : Type*} [Fintype V] (H : SimpleGraph V) (m : ℕ)
+noncomputable def delGraphApexJoinEquiv {V : Type*} [Fintype V] (H : SimpleGraph V) (m : ℕ)
@@ -361 +365,4 @@
-end LD3
+
+end
+
+end KGen
```
<!-- PORT-DIFF-END tutte-berge -->

### hairy-k-from-pr214

Origin: `research/dossiers/strong-clique-c6-free-delta7-k3-lean/lean/LD7/Sanity.lean` at `a5d888222c6ddeb0cfe29c46ae2f65b545d5c2df`.

Origin SHA-256: `5ce7eb42b06007910e609a0f1e343ec9cc62378843ece2652f66d049ab9eaa97`.

Destination order: `lean/KGen/Sanity_HairyK.lean`.

<!-- PORT-DIFF-BEGIN hairy-k-from-pr214 -->
```diff
--- a5d888222c6ddeb0cfe29c46ae2f65b545d5c2df:research/dossiers/strong-clique-c6-free-delta7-k3-lean/lean/LD7/Sanity.lean
+++ lean/KGen/Sanity_HairyK.lean
@@ -1,4 +1,10 @@
-/-
-  `LD7/Sanity.lean`: Sharpness witnesses (`hairyK5Delta_d7` for all `7 ≤ Δ`, concrete
-  `Δ = 7` on `Fin 20` (`|C| = 25`) and `Δ = 8` on `Fin 25` (`|C| = 30`)) and non-vacuity checks
-  (`Fin 0` and `ExtR3` `F₁` witness on `Fin 6` inside isolated `section ClassicalSanity`).
+module
+
+public import KGen.Main
+public import KGen.CCKP43M.Defs_B
+
+/-!
+  #26 `KGen.Sanity_HairyK`: Exact general-`k` sharpness family `hairyKDelta k Δ` (`H_{k, Δ}`),
+  anti-vacuity theorem instantiating `KGen.c2kfree_strongClique_le_maxDegree`, concrete
+  boundary witnesses (`k = 3, Δ = 13` -> `55`; `k = 4, Δ = 18` -> `105`), and `Fin 0`
+  empty-graph non-vacuity.
@@ -7,52 +13,86 @@
-import LD7.Main
-
-namespace LD7
-
-open SimpleGraph CCKP43 LD3 LD8
-
-def hairyK5DeltaAdj (Δ : ℕ) (u v : Fin (5 * (Δ - 3))) : Bool :=
-  u != v && ((u.1 < 5 && v.1 < 5) ||
-    (u.1 < 5 && 5 ≤ v.1 && v.1 % 5 == u.1) ||
-    (v.1 < 5 && 5 ≤ u.1 && u.1 % 5 == v.1))
-
-def hairyK5Delta (Δ : ℕ) : SimpleGraph (Fin (5 * (Δ - 3))) where
-  Adj u v := hairyK5DeltaAdj Δ u v = true
-  symm := ⟨fun u v h => by
-    simp only [hairyK5DeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
-      decide_eq_true_eq] at h ⊢
-    rcases h with ⟨hne, (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩⟩
-    · exact ⟨hne.symm, Or.inl (Or.inl ⟨h2, h1⟩)⟩
-    · exact ⟨hne.symm, Or.inr ⟨⟨h1, h2⟩, h3⟩⟩
-    · exact ⟨hne.symm, Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩)⟩⟩
-  loopless := ⟨fun u h => by simp [hairyK5DeltaAdj] at h⟩
-
-instance (Δ : ℕ) : DecidableRel (hairyK5Delta Δ).Adj :=
-  fun u v => inferInstanceAs (Decidable (hairyK5DeltaAdj Δ u v = true))
-
-def hairyK5DeltaEdges (Δ : ℕ) : Finset (Sym2 (Fin (5 * (Δ - 3)))) :=
-  (hairyK5Delta Δ).edgeFinset
-
-private lemma hairyK5Delta_adj_iff {Δ : ℕ} {u v : Fin (5 * (Δ - 3))} :
-    (hairyK5Delta Δ).Adj u v ↔
-      u ≠ v ∧ ((u.1 < 5 ∧ v.1 < 5) ∨
-        (u.1 < 5 ∧ 5 ≤ v.1 ∧ v.1 % 5 = u.1) ∨
-        (v.1 < 5 ∧ 5 ≤ u.1 ∧ u.1 % 5 = v.1)) := by
-  change hairyK5DeltaAdj Δ u v = true ↔ _
-  simp only [hairyK5DeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
-    decide_eq_true_eq, and_assoc, or_assoc]
-
-private lemma card_lt5_fin (N : ℕ) (hN : 5 ≤ N) :
-    (Finset.univ.filter fun v : Fin N => v.1 < 5).card = 5 := by
-  refine (Finset.card_bij (fun (v : Fin N) hv => (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Fin 5))
-    ?_ ?_ ?_).trans (by rw [Finset.card_univ, Fintype.card_fin])
-  · intro _ _; exact Finset.mem_univ _
-  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
-  · intro b _
-    exact ⟨⟨b.1, lt_of_lt_of_le b.2 hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
-
-private lemma hairyK5Delta_degree_core {Δ : ℕ} (hΔ : 5 ≤ Δ) {u : Fin (5 * (Δ - 3))}
-    (hu : u.1 < 5) : (hairyK5Delta Δ).degree u = Δ := by
-  rw [← SimpleGraph.card_neighborFinset_eq_degree]
-  let A := Finset.univ.filter fun v : Fin (5 * (Δ - 3)) => v.1 < 5 ∧ v ≠ u
-  let B := Finset.univ.filter fun v : Fin (5 * (Δ - 3)) => 5 ≤ v.1 ∧ v.1 % 5 = u.1
-  have hAB : (hairyK5Delta Δ).neighborFinset u = A ∪ B := by
+namespace KGen
+
+open SimpleGraph
+
+@[expose] public section
+
+/-- Boolean adjacency predicate for `H_{k, Δ}` on `Fin ((2 * k - 1) * (Δ + 3 - 2 * k))`:
+    vertices `< 2 * k - 1` form a `K_{2k - 1}` core, and each remaining vertex `v ≥ 2 * k - 1`
+    is a leaf attached uniquely to core vertex `v % (2 * k - 1)`. -/
+def hairyKDeltaAdj (k Δ : ℕ) (u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) : Bool :=
+  let c := 2 * k - 1
+  (u.1 != v.1) &&
+    ((decide (u.1 < c) && decide (v.1 < c)) ||
+     (decide (u.1 < c) && decide (c ≤ v.1) && decide (v.1 % c = u.1)) ||
+     (decide (v.1 < c) && decide (c ≤ u.1) && decide (u.1 % c = v.1)))
+
+lemma hairyKDeltaAdj_symm (k Δ : ℕ) {u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} :
+    hairyKDeltaAdj k Δ u v = true → hairyKDeltaAdj k Δ v u = true := by
+  simp only [hairyKDeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
+    and_assoc]
+  intro h
+  refine ⟨h.1.symm, ?_⟩
+  rcases h.2 with (⟨hu, hv⟩ | ⟨hu, hv, hmod⟩) | ⟨hv, hu, hmod⟩
+  · exact Or.inl (Or.inl ⟨hv, hu⟩)
+  · exact Or.inr ⟨hu, hv, hmod⟩
+  · exact Or.inl (Or.inr ⟨hv, hu, hmod⟩)
+
+lemma hairyKDeltaAdj_irrefl (k Δ : ℕ) (u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) :
+    hairyKDeltaAdj k Δ u u ≠ true := by
+  simp [hairyKDeltaAdj]
+
+/-- The extremal `C_{2k}`-free graph `H_{k, Δ}` with maximum degree `Δ` and
+    `(2 * k - 1) * (Δ - k + 1)` strong-clique edges. -/
+def hairyKDelta (k Δ : ℕ) : SimpleGraph (Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) where
+  Adj u v := hairyKDeltaAdj k Δ u v = true
+  symm := ⟨fun _ _ h => hairyKDeltaAdj_symm k Δ h⟩
+  loopless := ⟨hairyKDeltaAdj_irrefl k Δ⟩
+
+/-- Computable `DecidableRel` instance for `hairyKDelta k Δ`. -/
+instance instDecidableRelHairyKDelta (k Δ : ℕ) : DecidableRel (hairyKDelta k Δ).Adj :=
+  fun u v => inferInstanceAs (Decidable (hairyKDeltaAdj k Δ u v = true))
+
+private lemma hairyKDelta_adj_iff (k Δ : ℕ) (u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) :
+    (hairyKDelta k Δ).Adj u v ↔
+      u.1 ≠ v.1 ∧
+        ((u.1 < 2 * k - 1 ∧ v.1 < 2 * k - 1) ∨
+         (u.1 < 2 * k - 1 ∧ 2 * k - 1 ≤ v.1 ∧ v.1 % (2 * k - 1) = u.1) ∨
+         (v.1 < 2 * k - 1 ∧ 2 * k - 1 ≤ u.1 ∧ u.1 % (2 * k - 1) = v.1)) := by
+  change hairyKDeltaAdj k Δ u v = true ↔ _
+  simp only [hairyKDeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
+    or_assoc, and_assoc]
+
+private lemma hairyKDelta_neighborFinset_leaf {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
+    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : 2 * k - 1 ≤ u.1) :
+    (hairyKDelta k Δ).neighborFinset u =
+      {⟨u.1 % (2 * k - 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega))
+        (Nat.le_mul_of_pos_right _ (by omega))⟩} := by
+  have hc : 0 < 2 * k - 1 := by omega
+  ext v
+  rw [SimpleGraph.mem_neighborFinset, hairyKDelta_adj_iff, Finset.mem_singleton]
+  constructor
+  · rintro ⟨hne, ⟨hu', _⟩ | ⟨hu', _⟩ | ⟨hv', _, hmod⟩⟩
+    · omega
+    · omega
+    · exact Fin.ext hmod.symm
+  · rintro rfl
+    have hlt : u.1 % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt u.1 hc
+    exact ⟨by dsimp only; omega, Or.inr (Or.inr ⟨hlt, hu, rfl⟩)⟩
+
+private lemma hairyKDelta_degree_leaf {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
+    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : 2 * k - 1 ≤ u.1) :
+    (hairyKDelta k Δ).degree u = 1 := by
+  rw [← SimpleGraph.card_neighborFinset_eq_degree, hairyKDelta_neighborFinset_leaf hk hΔ hu,
+    Finset.card_singleton]
+
+private lemma hairyKDelta_coreVerts_card (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ) :
+    (Finset.univ.filter
+      (fun v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k)) => v.1 < 2 * k - 1)).card = 2 * k - 1 := by
+  let c := 2 * k - 1
+  let N := c * (Δ + 3 - 2 * k)
+  have hm : 0 < Δ + 3 - 2 * k := by omega
+  let emb : Fin c ↪ Fin N :=
+    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_right c hm)⟩,
+      fun a b h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
+  have hsub : Finset.univ.filter (fun v : Fin N => v.1 < c) =
+      (Finset.univ : Finset (Fin c)).map emb := by
@@ -60,2 +100 @@
-    simp only [A, B, mem_neighborFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
-      true_and, hairyK5Delta_adj_iff]
+    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
@@ -63,4 +102,21 @@
-    · rintro ⟨hne, h⟩
-      rcases h with ⟨_, hv5⟩ | ⟨_, hv5, hmod⟩ | ⟨hv5, hu5, _⟩
-      · exact Or.inl ⟨hv5, hne.symm⟩
-      · exact Or.inr ⟨hv5, hmod⟩
+    · intro hv; exact ⟨⟨v.1, hv⟩, rfl⟩
+    · rintro ⟨i, hi⟩
+      have hv : v.1 = i.1 := congrArg (Fin.val : Fin N → ℕ) hi.symm
+      rw [hv]; exact i.2
+  rw [hsub, Finset.card_map, Finset.card_fin]
+
+private lemma hairyKDelta_degree_core {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
+    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : u.1 < 2 * k - 1) :
+    (hairyKDelta k Δ).degree u = Δ := by
+  let c := 2 * k - 1
+  let N := c * (Δ + 3 - 2 * k)
+  let A := (Finset.univ.filter (fun v : Fin N => v.1 < c)).erase u
+  let B := Finset.univ.filter (fun v : Fin N => c ≤ v.1 ∧ v.1 % c = u.1)
+  have hunion : (hairyKDelta k Δ).neighborFinset u = A ∪ B := by
+    ext v
+    rw [SimpleGraph.mem_neighborFinset, hairyKDelta_adj_iff, Finset.mem_union,
+      Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
+    constructor
+    · rintro ⟨hne, ⟨_, hv⟩ | ⟨_, hvc, hmod⟩ | ⟨hv, _, _⟩⟩
+      · exact Or.inl ⟨fun h => hne (congrArg Fin.val h.symm), Finset.mem_univ _, hv⟩
+      · exact Or.inr ⟨Finset.mem_univ _, hvc, hmod⟩
@@ -68,5 +124,8 @@
-    · rintro (⟨hv5, hvu⟩ | ⟨hv5, hmod⟩)
-      · exact ⟨hvu.symm, Or.inl ⟨hu, hv5⟩⟩
-      · exact ⟨fun heq => by subst heq; omega, Or.inr (Or.inl ⟨hu, hv5, hmod⟩)⟩
-  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun v hvA hvB => by
-    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
+    · rintro (⟨hvu, _, hv⟩ | ⟨_, hvc, hmod⟩)
+      · exact ⟨fun h => hvu (Fin.ext h.symm), Or.inl ⟨hu, hv⟩⟩
+      · exact ⟨by omega, Or.inr (Or.inl ⟨hu, hvc, hmod⟩)⟩
+  have hdisj : Disjoint A B := by
+    rw [Finset.disjoint_left]
+    intro v hvA hvB
+    have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hvA).2).2
+    have h2 := (Finset.mem_filter.mp hvB).2.1
@@ -74,41 +133,47 @@
-  have hA : A.card = 4 := by
-    let u5 : Fin 5 := ⟨u.1, hu⟩
-    have hbij : A.card = ((Finset.univ : Finset (Fin 5)).erase u5).card := by
-      refine Finset.card_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2.1⟩) ?_ ?_ ?_
-      · intro v hv
-        have hv' := (Finset.mem_filter.mp hv).2
-        simp only [Finset.mem_erase, Finset.mem_univ, and_true, u5]
-        intro h; exact hv'.2 (Fin.ext (Fin.mk.inj h))
-      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
-      · intro b hb
-        simp only [Finset.mem_erase, Finset.mem_univ, and_true, u5] at hb
-        refine ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2,
-          fun h => hb (Fin.ext (Fin.mk.inj h))⟩, rfl⟩
-    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u5), Finset.card_univ, Fintype.card_fin]
-  have hB : B.card = Δ - 4 := by
-    have hbij : B.card = (Finset.univ : Finset (Fin (Δ - 4))).card := by
-      refine Finset.card_bij (fun v hv => ⟨v.1 / 5 - 1, by
-        have hv' := (Finset.mem_filter.mp hv).2
-        have hlt : v.1 < 5 * (Δ - 3) := v.2
-        have : v.1 / 5 < Δ - 3 := Nat.div_lt_iff_lt_mul (by omega) |>.mpr (by omega)
-        have : 1 ≤ v.1 / 5 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
-        omega⟩) ?_ ?_ ?_
-      · intro _ _; exact Finset.mem_univ _
-      · intro a ha b hb h
-        have ha' := (Finset.mem_filter.mp ha).2
-        have hb' := (Finset.mem_filter.mp hb).2
-        have ha1 : 1 ≤ a.1 / 5 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
-        have hb1 : 1 ≤ b.1 / 5 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
-        have hdiv : a.1 / 5 = b.1 / 5 := by have := Fin.mk.inj h; omega
-        have haeq := Nat.div_add_mod a.1 5
-        have hbeq := Nat.div_add_mod b.1 5
-        exact Fin.ext (by omega)
-      · intro q _
-        have hlt : 5 * (q.1 + 1) + u.1 < 5 * (Δ - 3) := by omega
-        have hmod : (5 * (q.1 + 1) + u.1) % 5 = u.1 := by omega
-        have hdiv : (5 * (q.1 + 1) + u.1) / 5 - 1 = q.1 := by omega
-        have hge5 : 5 ≤ 5 * (q.1 + 1) + u.1 := by omega
-        refine ⟨⟨5 * (q.1 + 1) + u.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge5, hmod⟩, ?_⟩
-        exact Fin.ext (by dsimp only; exact hdiv)
-    rw [hbij, Finset.card_univ, Fintype.card_fin]
-  rw [hAB, Finset.card_union_of_disjoint hdisj, hA, hB]
+  have hA_card : A.card = 2 * k - 2 := by
+    have hcore := hairyKDelta_coreVerts_card k Δ hk hΔ
+    have hu_in : u ∈ Finset.univ.filter (fun v : Fin N => v.1 < c) :=
+      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
+    dsimp only [A]
+    rw [Finset.card_erase_of_mem hu_in]
+    change (Finset.univ.filter
+      (fun v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k)) => v.1 < 2 * k - 1)).card - 1 = 2 * k - 2
+    rw [hcore]
+    omega
+  have hB_card : B.card = Δ + 2 - 2 * k := by
+    have hu' : u.1 < c := hu
+    have hc_pos : 0 < c := by dsimp [c]; omega
+    let embB : Fin (Δ + 2 - 2 * k) ↪ Fin N :=
+      ⟨fun j => ⟨c * (j.1 + 1) + u.1, by
+          have hj : j.1 + 2 ≤ Δ + 3 - 2 * k := by omega
+          have hj2 : j.1 + 2 = (j.1 + 1) + 1 := by omega
+          calc c * (j.1 + 1) + u.1 < c * (j.1 + 1) + c := Nat.add_lt_add_left hu' _
+            _ = c * (j.1 + 2) := by rw [hj2, Nat.mul_add c (j.1 + 1) 1, Nat.mul_one]
+            _ ≤ c * (Δ + 3 - 2 * k) := Nat.mul_le_mul_left c hj⟩,
+        fun a b h => by
+          have hv : c * (a.1 + 1) + u.1 = c * (b.1 + 1) + u.1 := congrArg (Fin.val : Fin N → ℕ) h
+          have h1 : (c * (a.1 + 1) + u.1) / c = a.1 + 1 := by
+            rw [Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hu', Nat.add_zero]
+          have h2 : (c * (b.1 + 1) + u.1) / c = b.1 + 1 := by
+            rw [Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hu', Nat.add_zero]
+          rw [hv] at h1
+          exact Fin.ext (by omega)⟩
+    have hsub : B = (Finset.univ : Finset (Fin (Δ + 2 - 2 * k))).map embB := by
+      ext v
+      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
+      constructor
+      · rintro ⟨hvc, hmod⟩
+        have hq_pos : 1 ≤ v.1 / c := Nat.div_pos hvc hc_pos
+        have hq_ub : v.1 / c < Δ + 3 - 2 * k := Nat.div_lt_of_lt_mul v.2
+        refine ⟨⟨v.1 / c - 1, by omega⟩, Fin.ext ?_⟩
+        change c * (v.1 / c - 1 + 1) + u.1 = v.1
+        have hs1 : v.1 / c - 1 + 1 = v.1 / c := by omega
+        rw [hs1, ← hmod, Nat.div_add_mod]
+      · rintro ⟨j, hj⟩
+        have hv : v.1 = c * (j.1 + 1) + u.1 := congrArg (Fin.val : Fin N → ℕ) hj.symm
+        rw [hv]
+        refine ⟨Nat.le_add_right_of_le (Nat.le_mul_of_pos_right c (Nat.succ_pos j.1)), ?_⟩
+        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu']
+    rw [hsub, Finset.card_map, Finset.card_fin]
+  rw [← SimpleGraph.card_neighborFinset_eq_degree, hunion, Finset.card_union_of_disjoint hdisj,
+    hA_card, hB_card]
@@ -117,94 +182,22 @@
-private lemma hairyK5Delta_degree_leaf {Δ : ℕ} (_hΔ : 5 ≤ Δ) {u : Fin (5 * (Δ - 3))}
-    (hu : 5 ≤ u.1) : (hairyK5Delta Δ).degree u = 1 := by
-  rw [← SimpleGraph.card_neighborFinset_eq_degree]
-  let u₀ : Fin (5 * (Δ - 3)) := ⟨u.1 % 5, by omega⟩
-  have heq : (hairyK5Delta Δ).neighborFinset u = {u₀} := by
-    ext v
-    simp only [mem_neighborFinset, Finset.mem_singleton, hairyK5Delta_adj_iff, Fin.ext_iff, u₀]
-    constructor
-    · rintro ⟨hne, h⟩
-      rcases h with ⟨hu5, _⟩ | ⟨hu5, _, _⟩ | ⟨hv5, _, hmod⟩
-      · omega
-      · omega
-      · exact hmod.symm
-    · intro hv
-      have hv5 : v.1 < 5 := by omega
-      exact ⟨Fin.ext_iff.not.mpr (by omega), Or.inr (Or.inr ⟨hv5, hu, hv.symm⟩)⟩
-  rw [heq, Finset.card_singleton]
-
-private lemma hairyK5Delta_maxDegree {Δ : ℕ} (hΔ : 5 ≤ Δ) :
-    (hairyK5Delta Δ).maxDegree = Δ := by
-  refine le_antisymm ?_ ?_
-  · unfold SimpleGraph.maxDegree
-    cases hm : (Finset.image (fun v => (hairyK5Delta Δ).degree v) Finset.univ).max with
-    | bot => simp
-    | coe d =>
-      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
-      have hdv : (hairyK5Delta Δ).degree v ≤ Δ := by
-        by_cases hv5 : v.1 < 5
-        · rw [hairyK5Delta_degree_core hΔ hv5]
-        · rw [hairyK5Delta_degree_leaf hΔ (by omega)]; omega
-      simpa [← hv] using hdv
-  · let z : Fin (5 * (Δ - 3)) := ⟨0, by omega⟩
-    calc Δ = (hairyK5Delta Δ).degree z := (hairyK5Delta_degree_core hΔ (by simp [z])).symm
-      _ ≤ (hairyK5Delta Δ).maxDegree := (hairyK5Delta Δ).degree_le_maxDegree z
-
-private lemma hairyK5Delta_c6free {Δ : ℕ} (hΔ : 5 ≤ Δ) :
-    ¬∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u),
-      p.IsCycle ∧ p.length = 6 := by
-  rintro ⟨u, p, hp, hlen⟩
-  have hlt5 : ∀ w ∈ p.support, w.1 < 5 := fun w hw => by
-    obtain ⟨a, b, hab, hwa, hwb⟩ := isCycle_exists_two_adj hp hw
-    by_contra hge
-    have hwa' := hairyK5Delta_adj_iff.mp hwa
-    have hwb' := hairyK5Delta_adj_iff.mp hwb
-    have ha : a.1 = w.1 % 5 := by rcases hwa'.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ <;> omega
-    have hb : b.1 = w.1 % 5 := by rcases hwb'.2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ <;> omega
-    exact hab (Fin.ext (by omega))
-  let C₅ := Finset.univ.filter fun v : Fin (5 * (Δ - 3)) => v.1 < 5
-  have hsub : p.support.tail.toFinset ⊆ C₅ := fun w hw => by
-    rw [List.mem_toFinset] at hw
-    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt5 w (List.mem_of_mem_tail hw)⟩
-  have hcard_tail : p.support.tail.toFinset.card = 6 := by
-    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support, hlen]
-  have hC₅ : C₅.card = 5 := card_lt5_fin (5 * (Δ - 3)) (by omega)
-  have hle := Finset.card_le_card hsub
-  omega
-
-private lemma hairyK5Delta_strongClique {Δ : ℕ} (_ : 5 ≤ Δ) :
-    ∀ e₁ ∈ hairyK5DeltaEdges Δ, ∀ e₂ ∈ hairyK5DeltaEdges Δ,
-      ∀ (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
-      (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := by
-  intro e₁ _ e₂ _ he₁ he₂
-  refine (strongAdj_iff_lineGraph_edist_le_two (hairyK5Delta Δ) ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).mp ?_
-  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
-  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
-  rw [SimpleGraph.mem_edgeSet, hairyK5Delta_adj_iff] at he₁ he₂
-  have pick : ∀ {u v : Fin (5 * (Δ - 3))},
-      (u.1 < 5 ∧ v.1 < 5) ∨ (u.1 < 5 ∧ 5 ≤ v.1 ∧ v.1 % 5 = u.1) ∨ (v.1 < 5 ∧ 5 ≤ u.1 ∧ u.1 % 5 = v.1) →
-      ∃ a ∈ s(u, v), a.1 < 5 := fun {u v} h => by
-    rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ | ⟨hv, _⟩
-    · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
-    · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
-    · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
-  obtain ⟨a, ha1, ha5⟩ := pick he₁.2
-  obtain ⟨b, hb2, hb5⟩ := pick he₂.2
-  refine ⟨a, b, ha1, hb2, ?_⟩
-  by_cases hab : a = b
-  · exact Or.inl hab
-  · exact Or.inr (hairyK5Delta_adj_iff.mpr ⟨hab, Or.inl ⟨ha5, hb5⟩⟩)
-
-private lemma hairyK5Delta_edges_card {Δ : ℕ} (hΔ : 5 ≤ Δ) :
-    (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 := by
-  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (hairyK5Delta Δ)
-  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (5 * (Δ - 3))))
-    (fun v => v.1 < 5) (fun v => (hairyK5Delta Δ).degree v)).symm
-  have h1 : ∑ v ∈ Finset.univ.filter (fun v : Fin (5 * (Δ - 3)) => v.1 < 5),
-      (hairyK5Delta Δ).degree v = 5 * Δ := by
-    rw [Finset.sum_congr rfl (fun v hv => hairyK5Delta_degree_core hΔ (Finset.mem_filter.mp hv).2),
-      Finset.sum_const, smul_eq_mul, card_lt5_fin (5 * (Δ - 3)) (by omega)]
-  have h2_card : (Finset.univ.filter fun v : Fin (5 * (Δ - 3)) => ¬v.1 < 5).card =
-      5 * (Δ - 3) - 5 := by
-    have hp := Finset.card_filter_add_card_filter_not (fun v : Fin (5 * (Δ - 3)) => v.1 < 5)
-      (s := Finset.univ)
-    rw [card_lt5_fin (5 * (Δ - 3)) (by omega), Finset.card_univ, Fintype.card_fin] at hp
+/-- **Sharpness for ALL `k ≥ 3` and ALL `Δ ≥ 2 * k - 1` (Proposition 1.1):** -/
+theorem hairyKDelta_sharp (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ) :
+    (hairyKDelta k Δ).maxDegree = Δ ∧
+    (¬ ∃ (u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) (p : (hairyKDelta k Δ).Walk u u),
+      p.IsCycle ∧ p.length = 2 * k) ∧
+    (∀ e ∈ (hairyKDelta k Δ).edgeFinset, e ∈ (hairyKDelta k Δ).edgeSet) ∧
+    (∀ e₁ ∈ (hairyKDelta k Δ).edgeFinset, ∀ e₂ ∈ (hairyKDelta k Δ).edgeFinset,
+      ∀ (he₁ : e₁ ∈ (hairyKDelta k Δ).edgeSet) (he₂ : e₂ ∈ (hairyKDelta k Δ).edgeSet),
+      (hairyKDelta k Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
+    (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) := by
+  let c := 2 * k - 1
+  let N := c * (Δ + 3 - 2 * k)
+  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
+  have hmax_le : (hairyKDelta k Δ).maxDegree ≤ Δ := by
+    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ Δ fun v => ?_
+    by_cases hv : v.1 < c
+    · rw [hairyKDelta_degree_core hk hΔ hv]
+    · rw [hairyKDelta_degree_leaf hk hΔ (by omega)]; omega
+  have hmax_ge : Δ ≤ (hairyKDelta k Δ).maxDegree := by
+    let v0 : Fin N := ⟨0, hN_pos⟩
+    have hdeg0 := hairyKDelta_degree_core hk hΔ (u := v0) (by dsimp [v0, c]; omega)
+    have hle := (hairyKDelta k Δ).degree_le_maxDegree v0
@@ -212,181 +205,142 @@
-  have h2 : ∑ v ∈ Finset.univ.filter (fun v : Fin (5 * (Δ - 3)) => ¬v.1 < 5),
-      (hairyK5Delta Δ).degree v = 5 * (Δ - 3) - 5 := by
-    rw [Finset.sum_congr rfl (fun v hv => hairyK5Delta_degree_leaf hΔ (by have := (Finset.mem_filter.mp hv).2; omega)),
-      Finset.sum_const, h2_card, smul_eq_mul, mul_one]
-  change (hairyK5Delta Δ).edgeFinset.card = 5 * Δ - 10
-  omega
-
-/-- Sharpness family at `7 ≤ Δ`: `hairyK5Delta Δ` has maximum degree `Δ`, is `C₆`-free,
-    and realizes a strong clique of size `5 * Δ - 10`. -/
-theorem hairyK5Delta_d7 (Δ : ℕ) (hΔ : 7 ≤ Δ) :
-    (hairyK5Delta Δ).maxDegree = Δ ∧
-      (¬∃ (u : Fin (5 * (Δ - 3))) (p : (hairyK5Delta Δ).Walk u u), p.IsCycle ∧ p.length = 6) ∧
-      (∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet) ∧
-      (∀ e₁ ∈ hairyK5DeltaEdges Δ, ∀ e₂ ∈ hairyK5DeltaEdges Δ,
-        ∀ (he₁ : e₁ ∈ (hairyK5Delta Δ).edgeSet) (he₂ : e₂ ∈ (hairyK5Delta Δ).edgeSet),
-        (hairyK5Delta Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
-      (hairyK5DeltaEdges Δ).card = 5 * Δ - 10 ∧
-      (hairyK5DeltaEdges Δ).card ≤ 5 * (hairyK5Delta Δ).maxDegree - 10 := by
-  have h5 : 5 ≤ Δ := by omega
-  have hmax := hairyK5Delta_maxDegree h5
-  have hC6 := hairyK5Delta_c6free h5
-  have hsub : ∀ e ∈ hairyK5DeltaEdges Δ, e ∈ (hairyK5Delta Δ).edgeSet := fun e he =>
-    (hairyK5Delta Δ).mem_edgeFinset.mp he
-  have hsc := hairyK5Delta_strongClique h5
-  have hcard := hairyK5Delta_edges_card h5
-  exact ⟨hmax, hC6, hsub, hsc, hcard,
-    c6free_strongClique_le_fin_d7 (hairyK5Delta Δ) (by omega) le_rfl hC6 (hairyK5DeltaEdges Δ) hsub hsc⟩
-
-/-- Concrete sharpness witness at `Δ = 7` on `Fin 20` (`|C| = 25 = 5 * 7 - 10`). -/
-theorem hairyK5Delta7_concrete :
-    (hairyK5Delta 7).maxDegree = 7 ∧
-      (hairyK5DeltaEdges 7).card = 25 ∧
-      (hairyK5DeltaEdges 7).card ≤ 5 * (hairyK5Delta 7).maxDegree - 10 := by
-  obtain ⟨hmax, _, _, _, hcard, hle⟩ := hairyK5Delta_d7 7 (by decide)
-  exact ⟨hmax, hcard, hle⟩
-
-/-- Concrete sharpness witness at `Δ = 8` on `Fin 25` (`|C| = 30 = 5 * 8 - 10`). -/
-theorem hairyK5Delta8_concrete :
-    (hairyK5Delta 8).maxDegree = 8 ∧
-      (hairyK5DeltaEdges 8).card = 30 ∧
-      (hairyK5DeltaEdges 8).card ≤ 5 * (hairyK5Delta 8).maxDegree - 10 := by
-  obtain ⟨hmax, _, _, _, hcard, hle⟩ := hairyK5Delta_d7 8 (by decide)
-  exact ⟨hmax, hcard, hle⟩
-
-/-- Non-vacuity check on `Fin 0` (empty graph). -/
-theorem empty_graph_nonvacuity_d7 :
-    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 7 ∧ (∅ : Finset (Sym2 (Fin 0))).card ≤ 5 * 7 - 10 := by
-  have hmax : (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ 7 := by decide
-  have hle := c6free_strongClique_le_fin_d7 (⊥ : SimpleGraph (Fin 0)) (Δ := 7)
-    (by decide) hmax (fun ⟨u, _⟩ => u.elim0) ∅ (by simp) (by simp)
-  exact ⟨hmax, hle⟩
-
-def f1Witness6Adj (u v : Fin 6) : Bool :=
-  u != v && ((u.1 = 0 && v.1 < 5) || (v.1 = 0 && u.1 < 5) ||
-    (u.1 = 1 && v.1 = 2) || (u.1 = 2 && v.1 = 1) ||
-    (u.1 = 2 && v.1 = 3) || (u.1 = 3 && v.1 = 2) ||
-    (u.1 = 3 && v.1 = 4) || (u.1 = 4 && v.1 = 3) ||
-    (u.1 = 5 && v.1 = 0) || (v.1 = 5 && u.1 = 0))
-
-def f1Witness6 : SimpleGraph (Fin 6) where
-  Adj u v := f1Witness6Adj u v = true
-  symm := ⟨fun u v h => by revert u v h; decide⟩
-  loopless := ⟨fun u h => by revert u h; decide⟩
-
-instance : DecidableRel f1Witness6.Adj :=
-  fun u v => inferInstanceAs (Decidable (f1Witness6Adj u v = true))
-
-def f1Witness6Edges : Finset (Sym2 (Fin 6)) := f1Witness6.edgeFinset
-def f1C₀ : Finset (Fin 6) := {0, 1, 2, 3, 4}
-
-private lemma f1Witness6_mem_edgeSet :
-    ∀ e ∈ f1Witness6Edges, e ∈ f1Witness6.edgeSet := fun _ he =>
-  f1Witness6.mem_edgeFinset.mp he
-
-private lemma f1Witness6_nbr5 : ∀ x : Fin 6, f1Witness6.Adj 5 x → x = 0 := by decide
-
-private lemma f1Witness6_isC6Free : IsC6Free f1Witness6 := by
-  rintro ⟨u, p, hp, hlen⟩
-  have hnot5 : ∀ w ∈ p.support, w ≠ 5 := fun w hw h5 => by
-    subst h5
-    obtain ⟨a, b, hab, ha, hb⟩ := isCycle_exists_two_adj hp hw
-    exact hab ((f1Witness6_nbr5 a ha).trans (f1Witness6_nbr5 b hb).symm)
-  have hsub : p.support.tail.toFinset ⊆ f1C₀ := fun w hw => by
-    rw [List.mem_toFinset] at hw
-    have hne5 := hnot5 w (List.mem_of_mem_tail hw)
-    fin_cases w <;> simp [f1C₀] at hne5 ⊢
-  have hcard_tail : p.support.tail.toFinset.card = 6 := by
-    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, p.length_support, hlen]
-  have hC5 : f1C₀.card = 5 := by decide
-  have := Finset.card_le_card hsub
-  omega
-
-private lemma f1Witness6_deg_le7 : ∀ v : Fin 6, f1Witness6.degree v ≤ 7 := by decide
-
-private lemma f1Witness6_strong :
-    ∀ u₁ v₁ u₂ v₂ : Fin 6, f1Witness6.Adj u₁ v₁ → f1Witness6.Adj u₂ v₂ →
-      u₁ = u₂ ∨ u₁ = v₂ ∨ v₁ = u₂ ∨ v₁ = v₂ ∨
-        f1Witness6.Adj u₁ u₂ ∨ f1Witness6.Adj u₁ v₂ ∨ f1Witness6.Adj v₁ u₂ ∨ f1Witness6.Adj v₁ v₂ := by
-  decide
-
-section ClassicalSanity
-
-open scoped Classical
-
-/-- Non-vacuity witness for `extR3_F1_props` & `extR3_forbidden_d7` at `Δ = 7`: explicit
-    `Fin 6` graph containing `F₁` on `C₀ = {0, 1, 2, 3, 4}` with external edge `(5, 0)`. -/
-theorem f1Witness6_d7 :
-    f1C₀.card = 5 ∧ f1C₀ = Finset.univ.filter (fun x : Fin 6 => x.1 < 5) ∧
-      ContainsF1 f1Witness6 f1C₀ ∧ ExtR3Props f1Witness6 f1C₀ ∧ IsC6Free f1Witness6 ∧
-      f1Witness6Edges.card ≤ 5 * 7 - 10 := by
-  have hC₀_card : f1C₀.card = 5 := by decide
-  have hC₀_filt : f1C₀ = Finset.univ.filter (fun x : Fin 6 => x.1 < 5) := by
-    ext x; simp [f1C₀]; omega
-  have hF1 : ContainsF1 f1Witness6 f1C₀ :=
-    ⟨0, by simp [f1C₀], 1, by simp [f1C₀], 2, by simp [f1C₀], 3, by simp [f1C₀],
-      4, by simp [f1C₀], by decide, by decide, by decide, by decide, by decide,
-      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
-      by decide, by decide, by decide, by decide, by decide⟩
-  have hext : ExtR3Props f1Witness6 f1C₀ := extR3_F1_props f1Witness6 hC₀_card hF1
-  have hC6 : IsC6Free f1Witness6 := f1Witness6_isC6Free
-  have hsub := f1Witness6_mem_edgeSet
-  have hS : IsStrongCliqueSet f1Witness6 f1Witness6Edges := by
-    refine ⟨hsub, fun e₁ he₁ e₂ he₂ => ?_⟩
-    have h1 := hsub e₁ he₁; have h2 := hsub e₂ he₂
-    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
-    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
-    rw [SimpleGraph.mem_edgeSet] at h1 h2
-    rcases f1Witness6_strong u₁ v₁ u₂ v₂ h1 h2 with h | h | h | h | h | h | h | h
-    · exact ⟨u₁, u₂, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, Or.inl h⟩
-    · exact ⟨u₁, v₂, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, Or.inl h⟩
-    · exact ⟨v₁, u₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, Or.inl h⟩
-    · exact ⟨v₁, v₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _, Or.inl h⟩
-    · exact ⟨u₁, u₂, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _, Or.inr h⟩
-    · exact ⟨u₁, v₂, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _, Or.inr h⟩
-    · exact ⟨v₁, u₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, Or.inr h⟩
-    · exact ⟨v₁, v₂, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _, Or.inr h⟩
-  have hdeg7_cl : ∀ (v : Fin 6) (inst : Fintype ↑(f1Witness6.neighborSet v)),
-      @SimpleGraph.degree (Fin 6) f1Witness6 v inst ≤ 7 := fun v inst => by
-    convert f1Witness6_deg_le7 v
-  have hdel0 : (delGraph (edgeInducedGraph f1Witness6 f1Witness6Edges hS.1) f1C₀).edgeFinset.card = 0 := by
-    have hnot5 : ∀ z : Fin 6, z ∉ f1C₀ → z = 5 := by decide
-    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
-    intro e he
-    induction e using Sym2.ind with | _ x y =>
-    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
-    have hx := x.2.2
-    have hy := y.2.2
-    have hxy : x.1 ≠ y.1 := fun h => (delGraph _ _).ne_of_adj he (Subtype.ext h)
-    exact hxy ((hnot5 x.1 hx).trans (hnot5 y.1 hy).symm)
-  have hcard_le := case_U_eq_5_d7_of_del0 f1Witness6 (by decide : 7 ≤ 7) (fun v => hdeg7_cl v _)
-    hC6 hS hC₀_card hdel0
-  exact ⟨hC₀_card, hC₀_filt, hF1, hext, hC6, hcard_le⟩
-
-/-- Explicit check connecting `f1Witness6` (`¬ IsExtR3Free`) with `extR3_forbidden_d7`. -/
-theorem extR3_forbidden_nonvacuity_d7 :
-    ¬ IsExtR3Free f1Witness6 ∧
-      (∀ (S : Finset (Sym2 (Fin 6))) (hS : IsStrongCliqueSet f1Witness6 S),
-        5 * 7 - 9 ≤ S.card → IsExtR3Free (edgeInducedGraph f1Witness6 S hS.1)) := by
-  have hC₀_card : f1C₀.card = 5 := by decide
-  have hF1 : ContainsF1 f1Witness6 f1C₀ :=
-    ⟨0, by simp [f1C₀], 1, by simp [f1C₀], 2, by simp [f1C₀], 3, by simp [f1C₀],
-      4, by simp [f1C₀], by decide, by decide, by decide, by decide, by decide,
-      by decide, by decide, by decide, by decide, by decide, by decide, by decide,
-      by decide, by decide, by decide, by decide, by decide⟩
-  have hnot_ext : ¬ IsExtR3Free f1Witness6 := fun h => (h f1C₀ hC₀_card).2.1 hF1
-  have hdeg7_cl : ∀ (v : Fin 6) (inst : Fintype ↑(f1Witness6.neighborSet v)),
-      @SimpleGraph.degree (Fin 6) f1Witness6 v inst ≤ 7 := fun v inst => by
-    convert f1Witness6_deg_le7 v
-  refine ⟨hnot_ext, fun S hS hS_lb =>
-    extR3_forbidden_d7 f1Witness6 (by decide : 7 ≤ 7) (fun v => hdeg7_cl v _) f1Witness6_isC6Free hS hS_lb⟩
-
-end ClassicalSanity
-
-end LD7
-
-#print axioms LD7.hairyK5Delta_d7
-#print axioms LD7.hairyK5Delta7_concrete
-#print axioms LD7.hairyK5Delta8_concrete
-#print axioms LD7.empty_graph_nonvacuity_d7
-#print axioms LD7.f1Witness6_d7
-#print axioms LD7.extR3_forbidden_nonvacuity_d7
\ No newline at end of file
+  have hmax : (hairyKDelta k Δ).maxDegree = Δ := le_antisymm hmax_le hmax_ge
+  have hC2k : ¬ ∃ (u : Fin N) (p : (hairyKDelta k Δ).Walk u u), p.IsCycle ∧ p.length = 2 * k := by
+    rintro ⟨u, p, hp, hplen⟩
+    have hcore : ∀ i < 2 * k, (p.getVert i).1 < c := by
+      intro i _
+      obtain ⟨a, b, hab, ha, hb⟩ := CCKP43M.isCycle_exists_two_adj hp (p.getVert_mem_support i)
+      by_contra hge
+      have ha' := ((hairyKDelta k Δ).mem_neighborFinset _ _).mpr ha
+      have hb' := ((hairyKDelta k Δ).mem_neighborFinset _ _).mpr hb
+      rw [hairyKDelta_neighborFinset_leaf hk hΔ (by omega), Finset.mem_singleton] at ha' hb'
+      exact hab (ha'.trans hb'.symm)
+    let S := (Finset.range (2 * k)).image fun i => (p.getVert i).1
+    have hS_inj : Set.InjOn (fun i => (p.getVert i).1) (Finset.range (2 * k) : Set ℕ) := by
+      intro i hi j hj heq
+      rw [Finset.mem_coe, Finset.mem_range] at hi hj
+      exact hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
+        (by rw [Set.mem_ofPred_eq]; omega) (Fin.ext heq)
+    have hS_card : S.card = 2 * k := by rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
+    have hS_sub : S ⊆ Finset.range c := by
+      intro v hv
+      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
+      exact Finset.mem_range.mpr (hcore i (Finset.mem_range.mp hi))
+    have hle := Finset.card_le_card hS_sub
+    rw [hS_card, Finset.card_range] at hle
+    omega
+  have hedges : ∀ e ∈ (hairyKDelta k Δ).edgeFinset, e ∈ (hairyKDelta k Δ).edgeSet :=
+    fun _ he => SimpleGraph.mem_edgeFinset.mp he
+  have hstrong : ∀ e₁ ∈ (hairyKDelta k Δ).edgeFinset, ∀ e₂ ∈ (hairyKDelta k Δ).edgeFinset,
+      ∀ (he₁ : e₁ ∈ (hairyKDelta k Δ).edgeSet) (he₂ : e₂ ∈ (hairyKDelta k Δ).edgeSet),
+      (hairyKDelta k Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := by
+    intro e₁ _ e₂ _ he₁ he₂
+    refine (CCKP43M.strongAdj_iff_lineGraph_edist_le_two (hairyKDelta k Δ)
+      ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).mp ?_
+    have hcore_ep : ∀ {e : Sym2 (Fin N)}, e ∈ (hairyKDelta k Δ).edgeSet → ∃ a ∈ e, a.1 < c := by
+      intro e he
+      rcases e with ⟨x, y⟩
+      have hxy := (hairyKDelta_adj_iff k Δ x y).mp he
+      rcases hxy.2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩
+      · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
+      · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
+      · exact ⟨y, Sym2.mem_mk_right _ _, hy⟩
+    obtain ⟨a, ha, hac⟩ := hcore_ep he₁
+    obtain ⟨b, hb, hbc⟩ := hcore_ep he₂
+    refine ⟨a, b, ha, hb, ?_⟩
+    by_cases hab : a = b
+    · exact Or.inl hab
+    · refine Or.inr ((hairyKDelta_adj_iff k Δ a b).mpr ?_)
+      exact ⟨fun h => hab (Fin.ext h), Or.inl ⟨hac, hbc⟩⟩
+  have hcard : (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) := by
+    let Cverts := Finset.univ.filter (fun v : Fin N => v.1 < c)
+    let Lverts := Finset.univ.filter (fun v : Fin N => ¬ v.1 < c)
+    have hC_card : Cverts.card = c := hairyKDelta_coreVerts_card k Δ hk hΔ
+    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
+      (p := fun v => v.1 < c)
+    have hL_card : Lverts.card = c * (Δ + 2 - 2 * k) := by
+      have hmul : c * (Δ + 3 - 2 * k) = c + c * (Δ + 2 - 2 * k) := by
+        rw [show Δ + 3 - 2 * k = 1 + (Δ + 2 - 2 * k) by omega, Nat.mul_add, Nat.mul_one]
+      rw [Finset.card_fin] at hpart
+      have hsumN : Cverts.card + Lverts.card = c * (Δ + 3 - 2 * k) := hpart
+      omega
+    have hdeg_sum := SimpleGraph.sum_degrees_eq_twice_card_edges (hairyKDelta k Δ)
+    have hsplit_sum : ∑ v : Fin N, (hairyKDelta k Δ).degree v =
+        ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v + ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v := by
+      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun v : Fin N => v.1 < c)]
+    have hC_sum : ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v = c * Δ := by
+      calc ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v = ∑ _v ∈ Cverts, Δ :=
+            Finset.sum_congr rfl fun v hv => hairyKDelta_degree_core hk hΔ (Finset.mem_filter.mp hv).2
+        _ = Cverts.card * Δ := by simp
+        _ = c * Δ := by rw [hC_card]
+    have hL_sum : ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v = c * (Δ + 2 - 2 * k) := by
+      calc ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v = ∑ _v ∈ Lverts, 1 :=
+            Finset.sum_congr rfl fun v hv =>
+              hairyKDelta_degree_leaf hk hΔ (by have := (Finset.mem_filter.mp hv).2; omega)
+        _ = Lverts.card := by simp
+        _ = c * (Δ + 2 - 2 * k) := hL_card
+    have hcomb : c * Δ + c * (Δ + 2 - 2 * k) = 2 * ((2 * k - 1) * (Δ - k + 1)) := by
+      rw [← Nat.mul_add]
+      have h1 : Δ + (Δ + 2 - 2 * k) = 2 * (Δ - k + 1) := by omega
+      rw [h1, Nat.mul_left_comm c 2 (Δ - k + 1)]
+    have htwo : 2 * (hairyKDelta k Δ).edgeFinset.card = 2 * ((2 * k - 1) * (Δ - k + 1)) :=
+      calc 2 * (hairyKDelta k Δ).edgeFinset.card
+          = ∑ v : Fin N, (hairyKDelta k Δ).degree v := hdeg_sum.symm
+        _ = ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v + ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v :=
+            hsplit_sum
+        _ = c * Δ + c * (Δ + 2 - 2 * k) := by rw [hC_sum, hL_sum]
+        _ = 2 * ((2 * k - 1) * (Δ - k + 1)) := hcomb
+    exact Nat.eq_of_mul_eq_mul_left (by decide) htwo
+  exact ⟨hmax, hC2k, hedges, hstrong, hcard⟩
+
+/-- **Anti-Vacuity & Exact Equality for ALL `k ≥ 3, 5 * k - 2 ≤ Δ`:**
+    Instantiates `KGen.c2kfree_strongClique_le_maxDegree` directly on `hairyKDelta k Δ`. -/
+theorem hairyKDelta_attains_theoremA1 (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) :
+    (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) ∧
+    (hairyKDelta k Δ).edgeFinset.card ≤ (2 * k - 1) * ((hairyKDelta k Δ).maxDegree - k + 1) := by
+  have hs := hairyKDelta_sharp k Δ hk (by omega)
+  have hΔ_max : 5 * k - 2 ≤ (hairyKDelta k Δ).maxDegree := by rw [hs.1]; exact hΔ
+  have hle := c2kfree_strongClique_le_maxDegree (hairyKDelta k Δ) hk hΔ_max hs.2.1
+    (hairyKDelta k Δ).edgeFinset hs.2.2.1 hs.2.2.2.1
+  exact ⟨hs.2.2.2.2, hle⟩
+
+/-- Concrete boundary witness for `k = 3, Δ = 13` (`55` edges, `maxDegree = 13`). -/
+theorem boundary_k3_d13 :
+    (hairyKDelta 3 13).edgeFinset.card = 55 ∧
+    (hairyKDelta 3 13).maxDegree = 13 ∧
+    (hairyKDelta 3 13).edgeFinset.card ≤ 5 * ((hairyKDelta 3 13).maxDegree - 3 + 1) := by
+  have hs := hairyKDelta_sharp 3 13 (by omega) (by omega)
+  have ha := hairyKDelta_attains_theoremA1 3 13 (by omega) (by omega)
+  have h1 : (hairyKDelta 3 13).edgeFinset.card = 55 := ha.1.trans (by decide)
+  have h2 : (hairyKDelta 3 13).maxDegree = 13 := hs.1
+  have h3 : (hairyKDelta 3 13).edgeFinset.card ≤ 5 * ((hairyKDelta 3 13).maxDegree - 3 + 1) := by
+    rw [h1, h2]
+  exact ⟨h1, h2, h3⟩
+
+/-- Concrete boundary witness for `k = 4, Δ = 18` (`105` edges, `maxDegree = 18`). -/
+theorem boundary_k4_d18 :
+    (hairyKDelta 4 18).edgeFinset.card = 105 ∧
+    (hairyKDelta 4 18).maxDegree = 18 ∧
+    (hairyKDelta 4 18).edgeFinset.card ≤ 7 * ((hairyKDelta 4 18).maxDegree - 4 + 1) := by
+  have hs := hairyKDelta_sharp 4 18 (by omega) (by omega)
+  have ha := hairyKDelta_attains_theoremA1 4 18 (by omega) (by omega)
+  have h1 : (hairyKDelta 4 18).edgeFinset.card = 105 := ha.1.trans (by decide)
+  have h2 : (hairyKDelta 4 18).maxDegree = 18 := hs.1
+  have h3 : (hairyKDelta 4 18).edgeFinset.card ≤ 7 * ((hairyKDelta 4 18).maxDegree - 4 + 1) := by
+    rw [h1, h2]
+  exact ⟨h1, h2, h3⟩
+
+/-- Empty-graph (`Fin 0`) non-vacuity check instantiating `c2kfree_strongClique_le_fin`. -/
+theorem empty_graph_nonvacuity (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) :
+    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ ∧
+    (∅ : Finset (Sym2 (Fin 0))).card ≤ (2 * k - 1) * (Δ - k + 1) := by
+  have hdeg : (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ := by
+    rw [SimpleGraph.maxDegree_bot_eq_zero]; omega
+  have hC2k : ¬ ∃ (u : Fin 0) (p : (⊥ : SimpleGraph (Fin 0)).Walk u u),
+      p.IsCycle ∧ p.length = 2 * k := by
+    rintro ⟨u, _⟩; exact Fin.elim0 u
+  have hle := c2kfree_strongClique_le_fin (⊥ : SimpleGraph (Fin 0)) hk hΔ hdeg hC2k
+    ∅ (fun _ h => by simp at h) (fun _ h => by simp at h)
+  exact ⟨hdeg, hle⟩
+
+end
+
+end KGen
```
<!-- PORT-DIFF-END hairy-k-from-pr214 -->

### hairy-k-vs-pr217

Origin: `research/dossiers/strong-clique-c6-free-delta6-k3-sat-lean/lean/D6/HairyK5_D6_Core.lean` at `02d4320ace3c902a76e08867b5bbeca3aa5c463a`.

Origin SHA-256: `d4ea7446b2b16789dffa02765da4d5fa4a1b8abf858cc8722cd5d36eb497610c`.

Destination order: `lean/KGen/Sanity_HairyK.lean`.

<!-- PORT-DIFF-BEGIN hairy-k-vs-pr217 -->
```diff
--- 02d4320ace3c902a76e08867b5bbeca3aa5c463a:research/dossiers/strong-clique-c6-free-delta6-k3-sat-lean/lean/D6/HairyK5_D6_Core.lean
+++ lean/KGen/Sanity_HairyK.lean
@@ -3 +3,2 @@
-public import D6.Core.Reduction
+public import KGen.Main
+public import KGen.CCKP43M.Defs_B
@@ -6,8 +7,4 @@
-# D6.HairyK5_D6_Core
-
-Unconditional sharpness lower bound (`k = 3, Δ = 6`) via the 15-vertex hairy `K₅`
-graph `H_{3,6}` (`hairyK5Graph6 : SimpleGraph (Fin 15)`):
-- core `K₅ = {0, 1, 2, 3, 4}` plus 2 pendant leaves `5 + c, 10 + c` per core vertex `c < 5`,
-- `MaxDegreeLe hairyK5Graph6 6` (`degree = 6` on core, `1` on leaves),
-- `IsStrongClique hairyK5Graph6 hairyK5Graph6.edgeFinset 20`,
-- `C6Free hairyK5Graph6` (`degree ≥ 2 ⇒ core < 5`, impossible injection `Fin 6 → Fin 5`).
+  #26 `KGen.Sanity_HairyK`: Exact general-`k` sharpness family `hairyKDelta k Δ` (`H_{k, Δ}`),
+  anti-vacuity theorem instantiating `KGen.c2kfree_strongClique_le_maxDegree`, concrete
+  boundary witnesses (`k = 3, Δ = 13` -> `55`; `k = 4, Δ = 18` -> `105`), and `Fin 0`
+  empty-graph non-vacuity.
@@ -16,4 +13,3 @@
-namespace D6
-
-open scoped Classical
-open SimpleGraph Finset
+namespace KGen
+
+open SimpleGraph
@@ -23,19 +19,56 @@
-/-- Adjacency predicate on `Fin 15` for the hairy `K₅` graph `H_{3,6}`:
-    core `K₅` on `{0,1,2,3,4}` plus pendant leaves `{5+c, 10+c}` per core vertex `c`. -/
-def hairyK5Adj6 (u v : Fin 15) : Prop :=
-  (u.1 < 5 ∧ v.1 < 5 ∧ u ≠ v) ∨
-  (u.1 < 5 ∧ (v.1 = u.1 + 5 ∨ v.1 = u.1 + 10)) ∨
-  (v.1 < 5 ∧ (u.1 = v.1 + 5 ∨ u.1 = v.1 + 10))
-
-/-- Explicit 15-vertex hairy `K₅` graph `H_{3,6}`. -/
-def hairyK5Graph6 : SimpleGraph (Fin 15) where
-  Adj := hairyK5Adj6
-  symm := ⟨by
-    rintro u v (⟨hu, hv, hne⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩)
-    · exact Or.inl ⟨hv, hu, hne.symm⟩
-    · exact Or.inr (Or.inr ⟨hu, hv⟩)
-    · exact Or.inr (Or.inl ⟨hv, hu⟩)⟩
-  loopless := ⟨by
-    intro u h
-    rcases h with ⟨_, _, hne⟩ | ⟨_, h⟩ | ⟨_, h⟩
-    · exact hne rfl
+/-- Boolean adjacency predicate for `H_{k, Δ}` on `Fin ((2 * k - 1) * (Δ + 3 - 2 * k))`:
+    vertices `< 2 * k - 1` form a `K_{2k - 1}` core, and each remaining vertex `v ≥ 2 * k - 1`
+    is a leaf attached uniquely to core vertex `v % (2 * k - 1)`. -/
+def hairyKDeltaAdj (k Δ : ℕ) (u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) : Bool :=
+  let c := 2 * k - 1
+  (u.1 != v.1) &&
+    ((decide (u.1 < c) && decide (v.1 < c)) ||
+     (decide (u.1 < c) && decide (c ≤ v.1) && decide (v.1 % c = u.1)) ||
+     (decide (v.1 < c) && decide (c ≤ u.1) && decide (u.1 % c = v.1)))
+
+lemma hairyKDeltaAdj_symm (k Δ : ℕ) {u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} :
+    hairyKDeltaAdj k Δ u v = true → hairyKDeltaAdj k Δ v u = true := by
+  simp only [hairyKDeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
+    and_assoc]
+  intro h
+  refine ⟨h.1.symm, ?_⟩
+  rcases h.2 with (⟨hu, hv⟩ | ⟨hu, hv, hmod⟩) | ⟨hv, hu, hmod⟩
+  · exact Or.inl (Or.inl ⟨hv, hu⟩)
+  · exact Or.inr ⟨hu, hv, hmod⟩
+  · exact Or.inl (Or.inr ⟨hv, hu, hmod⟩)
+
+lemma hairyKDeltaAdj_irrefl (k Δ : ℕ) (u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) :
+    hairyKDeltaAdj k Δ u u ≠ true := by
+  simp [hairyKDeltaAdj]
+
+/-- The extremal `C_{2k}`-free graph `H_{k, Δ}` with maximum degree `Δ` and
+    `(2 * k - 1) * (Δ - k + 1)` strong-clique edges. -/
+def hairyKDelta (k Δ : ℕ) : SimpleGraph (Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) where
+  Adj u v := hairyKDeltaAdj k Δ u v = true
+  symm := ⟨fun _ _ h => hairyKDeltaAdj_symm k Δ h⟩
+  loopless := ⟨hairyKDeltaAdj_irrefl k Δ⟩
+
+/-- Computable `DecidableRel` instance for `hairyKDelta k Δ`. -/
+instance instDecidableRelHairyKDelta (k Δ : ℕ) : DecidableRel (hairyKDelta k Δ).Adj :=
+  fun u v => inferInstanceAs (Decidable (hairyKDeltaAdj k Δ u v = true))
+
+private lemma hairyKDelta_adj_iff (k Δ : ℕ) (u v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) :
+    (hairyKDelta k Δ).Adj u v ↔
+      u.1 ≠ v.1 ∧
+        ((u.1 < 2 * k - 1 ∧ v.1 < 2 * k - 1) ∨
+         (u.1 < 2 * k - 1 ∧ 2 * k - 1 ≤ v.1 ∧ v.1 % (2 * k - 1) = u.1) ∨
+         (v.1 < 2 * k - 1 ∧ 2 * k - 1 ≤ u.1 ∧ u.1 % (2 * k - 1) = v.1)) := by
+  change hairyKDeltaAdj k Δ u v = true ↔ _
+  simp only [hairyKDeltaAdj, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq,
+    or_assoc, and_assoc]
+
+private lemma hairyKDelta_neighborFinset_leaf {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
+    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : 2 * k - 1 ≤ u.1) :
+    (hairyKDelta k Δ).neighborFinset u =
+      {⟨u.1 % (2 * k - 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega))
+        (Nat.le_mul_of_pos_right _ (by omega))⟩} := by
+  have hc : 0 < 2 * k - 1 := by omega
+  ext v
+  rw [SimpleGraph.mem_neighborFinset, hairyKDelta_adj_iff, Finset.mem_singleton]
+  constructor
+  · rintro ⟨hne, ⟨hu', _⟩ | ⟨hu', _⟩ | ⟨hv', _, hmod⟩⟩
@@ -43,9 +76,25 @@
-    · omega⟩
-
-private lemma hairyK5Graph6_deg_leaf {v : Fin 15} (hv : 5 ≤ v.1) :
-    hairyK5Graph6.degree v = 1 := by
-  let c : Fin 15 := ⟨v.1 % 5, by omega⟩
-  have hnf : hairyK5Graph6.neighborFinset v = {c} := by
-    ext w
-    rw [hairyK5Graph6.mem_neighborFinset, Finset.mem_singleton]
-    change hairyK5Adj6 v w ↔ w = c
+    · omega
+    · exact Fin.ext hmod.symm
+  · rintro rfl
+    have hlt : u.1 % (2 * k - 1) < 2 * k - 1 := Nat.mod_lt u.1 hc
+    exact ⟨by dsimp only; omega, Or.inr (Or.inr ⟨hlt, hu, rfl⟩)⟩
+
+private lemma hairyKDelta_degree_leaf {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
+    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : 2 * k - 1 ≤ u.1) :
+    (hairyKDelta k Δ).degree u = 1 := by
+  rw [← SimpleGraph.card_neighborFinset_eq_degree, hairyKDelta_neighborFinset_leaf hk hΔ hu,
+    Finset.card_singleton]
+
+private lemma hairyKDelta_coreVerts_card (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ) :
+    (Finset.univ.filter
+      (fun v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k)) => v.1 < 2 * k - 1)).card = 2 * k - 1 := by
+  let c := 2 * k - 1
+  let N := c * (Δ + 3 - 2 * k)
+  have hm : 0 < Δ + 3 - 2 * k := by omega
+  let emb : Fin c ↪ Fin N :=
+    ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_right c hm)⟩,
+      fun a b h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
+  have hsub : Finset.univ.filter (fun v : Fin N => v.1 < c) =
+      (Finset.univ : Finset (Fin c)).map emb := by
+    ext v
+    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
@@ -53,2 +102,21 @@
-    · intro h
-      rcases h with ⟨hv5, _, _⟩ | ⟨hv5, _⟩ | ⟨hw5, hvw⟩
+    · intro hv; exact ⟨⟨v.1, hv⟩, rfl⟩
+    · rintro ⟨i, hi⟩
+      have hv : v.1 = i.1 := congrArg (Fin.val : Fin N → ℕ) hi.symm
+      rw [hv]; exact i.2
+  rw [hsub, Finset.card_map, Finset.card_fin]
+
+private lemma hairyKDelta_degree_core {k Δ : ℕ} (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ)
+    {u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))} (hu : u.1 < 2 * k - 1) :
+    (hairyKDelta k Δ).degree u = Δ := by
+  let c := 2 * k - 1
+  let N := c * (Δ + 3 - 2 * k)
+  let A := (Finset.univ.filter (fun v : Fin N => v.1 < c)).erase u
+  let B := Finset.univ.filter (fun v : Fin N => c ≤ v.1 ∧ v.1 % c = u.1)
+  have hunion : (hairyKDelta k Δ).neighborFinset u = A ∪ B := by
+    ext v
+    rw [SimpleGraph.mem_neighborFinset, hairyKDelta_adj_iff, Finset.mem_union,
+      Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
+    constructor
+    · rintro ⟨hne, ⟨_, hv⟩ | ⟨_, hvc, hmod⟩ | ⟨hv, _, _⟩⟩
+      · exact Or.inl ⟨fun h => hne (congrArg Fin.val h.symm), Finset.mem_univ _, hv⟩
+      · exact Or.inr ⟨Finset.mem_univ _, hvc, hmod⟩
@@ -56,7 +124,140 @@
-      · omega
-      · apply Fin.ext
-        dsimp [c]
-        omega
-    · intro rfl
-      refine Or.inr (Or.inr ⟨by dsimp [c]; omega, ?_⟩)
-      dsimp [c]
+    · rintro (⟨hvu, _, hv⟩ | ⟨_, hvc, hmod⟩)
+      · exact ⟨fun h => hvu (Fin.ext h.symm), Or.inl ⟨hu, hv⟩⟩
+      · exact ⟨by omega, Or.inr (Or.inl ⟨hu, hvc, hmod⟩)⟩
+  have hdisj : Disjoint A B := by
+    rw [Finset.disjoint_left]
+    intro v hvA hvB
+    have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hvA).2).2
+    have h2 := (Finset.mem_filter.mp hvB).2.1
+    omega
+  have hA_card : A.card = 2 * k - 2 := by
+    have hcore := hairyKDelta_coreVerts_card k Δ hk hΔ
+    have hu_in : u ∈ Finset.univ.filter (fun v : Fin N => v.1 < c) :=
+      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
+    dsimp only [A]
+    rw [Finset.card_erase_of_mem hu_in]
+    change (Finset.univ.filter
+      (fun v : Fin ((2 * k - 1) * (Δ + 3 - 2 * k)) => v.1 < 2 * k - 1)).card - 1 = 2 * k - 2
+    rw [hcore]
+    omega
+  have hB_card : B.card = Δ + 2 - 2 * k := by
+    have hu' : u.1 < c := hu
+    have hc_pos : 0 < c := by dsimp [c]; omega
+    let embB : Fin (Δ + 2 - 2 * k) ↪ Fin N :=
+      ⟨fun j => ⟨c * (j.1 + 1) + u.1, by
+          have hj : j.1 + 2 ≤ Δ + 3 - 2 * k := by omega
+          have hj2 : j.1 + 2 = (j.1 + 1) + 1 := by omega
+          calc c * (j.1 + 1) + u.1 < c * (j.1 + 1) + c := Nat.add_lt_add_left hu' _
+            _ = c * (j.1 + 2) := by rw [hj2, Nat.mul_add c (j.1 + 1) 1, Nat.mul_one]
+            _ ≤ c * (Δ + 3 - 2 * k) := Nat.mul_le_mul_left c hj⟩,
+        fun a b h => by
+          have hv : c * (a.1 + 1) + u.1 = c * (b.1 + 1) + u.1 := congrArg (Fin.val : Fin N → ℕ) h
+          have h1 : (c * (a.1 + 1) + u.1) / c = a.1 + 1 := by
+            rw [Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hu', Nat.add_zero]
+          have h2 : (c * (b.1 + 1) + u.1) / c = b.1 + 1 := by
+            rw [Nat.mul_add_div hc_pos, Nat.div_eq_of_lt hu', Nat.add_zero]
+          rw [hv] at h1
+          exact Fin.ext (by omega)⟩
+    have hsub : B = (Finset.univ : Finset (Fin (Δ + 2 - 2 * k))).map embB := by
+      ext v
+      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
+      constructor
+      · rintro ⟨hvc, hmod⟩
+        have hq_pos : 1 ≤ v.1 / c := Nat.div_pos hvc hc_pos
+        have hq_ub : v.1 / c < Δ + 3 - 2 * k := Nat.div_lt_of_lt_mul v.2
+        refine ⟨⟨v.1 / c - 1, by omega⟩, Fin.ext ?_⟩
+        change c * (v.1 / c - 1 + 1) + u.1 = v.1
+        have hs1 : v.1 / c - 1 + 1 = v.1 / c := by omega
+        rw [hs1, ← hmod, Nat.div_add_mod]
+      · rintro ⟨j, hj⟩
+        have hv : v.1 = c * (j.1 + 1) + u.1 := congrArg (Fin.val : Fin N → ℕ) hj.symm
+        rw [hv]
+        refine ⟨Nat.le_add_right_of_le (Nat.le_mul_of_pos_right c (Nat.succ_pos j.1)), ?_⟩
+        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu']
+    rw [hsub, Finset.card_map, Finset.card_fin]
+  rw [← SimpleGraph.card_neighborFinset_eq_degree, hunion, Finset.card_union_of_disjoint hdisj,
+    hA_card, hB_card]
+  omega
+
+/-- **Sharpness for ALL `k ≥ 3` and ALL `Δ ≥ 2 * k - 1` (Proposition 1.1):** -/
+theorem hairyKDelta_sharp (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 2 * k - 1 ≤ Δ) :
+    (hairyKDelta k Δ).maxDegree = Δ ∧
+    (¬ ∃ (u : Fin ((2 * k - 1) * (Δ + 3 - 2 * k))) (p : (hairyKDelta k Δ).Walk u u),
+      p.IsCycle ∧ p.length = 2 * k) ∧
+    (∀ e ∈ (hairyKDelta k Δ).edgeFinset, e ∈ (hairyKDelta k Δ).edgeSet) ∧
+    (∀ e₁ ∈ (hairyKDelta k Δ).edgeFinset, ∀ e₂ ∈ (hairyKDelta k Δ).edgeFinset,
+      ∀ (he₁ : e₁ ∈ (hairyKDelta k Δ).edgeSet) (he₂ : e₂ ∈ (hairyKDelta k Δ).edgeSet),
+      (hairyKDelta k Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2) ∧
+    (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) := by
+  let c := 2 * k - 1
+  let N := c * (Δ + 3 - 2 * k)
+  have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
+  have hmax_le : (hairyKDelta k Δ).maxDegree ≤ Δ := by
+    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ Δ fun v => ?_
+    by_cases hv : v.1 < c
+    · rw [hairyKDelta_degree_core hk hΔ hv]
+    · rw [hairyKDelta_degree_leaf hk hΔ (by omega)]; omega
+  have hmax_ge : Δ ≤ (hairyKDelta k Δ).maxDegree := by
+    let v0 : Fin N := ⟨0, hN_pos⟩
+    have hdeg0 := hairyKDelta_degree_core hk hΔ (u := v0) (by dsimp [v0, c]; omega)
+    have hle := (hairyKDelta k Δ).degree_le_maxDegree v0
+    omega
+  have hmax : (hairyKDelta k Δ).maxDegree = Δ := le_antisymm hmax_le hmax_ge
+  have hC2k : ¬ ∃ (u : Fin N) (p : (hairyKDelta k Δ).Walk u u), p.IsCycle ∧ p.length = 2 * k := by
+    rintro ⟨u, p, hp, hplen⟩
+    have hcore : ∀ i < 2 * k, (p.getVert i).1 < c := by
+      intro i _
+      obtain ⟨a, b, hab, ha, hb⟩ := CCKP43M.isCycle_exists_two_adj hp (p.getVert_mem_support i)
+      by_contra hge
+      have ha' := ((hairyKDelta k Δ).mem_neighborFinset _ _).mpr ha
+      have hb' := ((hairyKDelta k Δ).mem_neighborFinset _ _).mpr hb
+      rw [hairyKDelta_neighborFinset_leaf hk hΔ (by omega), Finset.mem_singleton] at ha' hb'
+      exact hab (ha'.trans hb'.symm)
+    let S := (Finset.range (2 * k)).image fun i => (p.getVert i).1
+    have hS_inj : Set.InjOn (fun i => (p.getVert i).1) (Finset.range (2 * k) : Set ℕ) := by
+      intro i hi j hj heq
+      rw [Finset.mem_coe, Finset.mem_range] at hi hj
+      exact hp.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
+        (by rw [Set.mem_ofPred_eq]; omega) (Fin.ext heq)
+    have hS_card : S.card = 2 * k := by rw [Finset.card_image_of_injOn hS_inj, Finset.card_range]
+    have hS_sub : S ⊆ Finset.range c := by
+      intro v hv
+      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
+      exact Finset.mem_range.mpr (hcore i (Finset.mem_range.mp hi))
+    have hle := Finset.card_le_card hS_sub
+    rw [hS_card, Finset.card_range] at hle
+    omega
+  have hedges : ∀ e ∈ (hairyKDelta k Δ).edgeFinset, e ∈ (hairyKDelta k Δ).edgeSet :=
+    fun _ he => SimpleGraph.mem_edgeFinset.mp he
+  have hstrong : ∀ e₁ ∈ (hairyKDelta k Δ).edgeFinset, ∀ e₂ ∈ (hairyKDelta k Δ).edgeFinset,
+      ∀ (he₁ : e₁ ∈ (hairyKDelta k Δ).edgeSet) (he₂ : e₂ ∈ (hairyKDelta k Δ).edgeSet),
+      (hairyKDelta k Δ).lineGraph.edist ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ≤ 2 := by
+    intro e₁ _ e₂ _ he₁ he₂
+    refine (CCKP43M.strongAdj_iff_lineGraph_edist_le_two (hairyKDelta k Δ)
+      ⟨e₁, he₁⟩ ⟨e₂, he₂⟩).mp ?_
+    have hcore_ep : ∀ {e : Sym2 (Fin N)}, e ∈ (hairyKDelta k Δ).edgeSet → ∃ a ∈ e, a.1 < c := by
+      intro e he
+      rcases e with ⟨x, y⟩
+      have hxy := (hairyKDelta_adj_iff k Δ x y).mp he
+      rcases hxy.2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy, _⟩
+      · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
+      · exact ⟨x, Sym2.mem_mk_left _ _, hx⟩
+      · exact ⟨y, Sym2.mem_mk_right _ _, hy⟩
+    obtain ⟨a, ha, hac⟩ := hcore_ep he₁
+    obtain ⟨b, hb, hbc⟩ := hcore_ep he₂
+    refine ⟨a, b, ha, hb, ?_⟩
+    by_cases hab : a = b
+    · exact Or.inl hab
+    · refine Or.inr ((hairyKDelta_adj_iff k Δ a b).mpr ?_)
+      exact ⟨fun h => hab (Fin.ext h), Or.inl ⟨hac, hbc⟩⟩
+  have hcard : (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) := by
+    let Cverts := Finset.univ.filter (fun v : Fin N => v.1 < c)
+    let Lverts := Finset.univ.filter (fun v : Fin N => ¬ v.1 < c)
+    have hC_card : Cverts.card = c := hairyKDelta_coreVerts_card k Δ hk hΔ
+    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
+      (p := fun v => v.1 < c)
+    have hL_card : Lverts.card = c * (Δ + 2 - 2 * k) := by
+      have hmul : c * (Δ + 3 - 2 * k) = c + c * (Δ + 2 - 2 * k) := by
+        rw [show Δ + 3 - 2 * k = 1 + (Δ + 2 - 2 * k) by omega, Nat.mul_add, Nat.mul_one]
+      rw [Finset.card_fin] at hpart
+      have hsumN : Cverts.card + Lverts.card = c * (Δ + 3 - 2 * k) := hpart
@@ -64,125 +265,78 @@
-  rw [← hairyK5Graph6.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
-
-private lemma hairyK5Graph6_core_card :
-    (Finset.univ.filter fun w : Fin 15 => w.1 < 5).card = 5 := by
-  have hbij : (Finset.univ : Finset (Fin 5)).card =
-      (Finset.univ.filter fun w : Fin 15 => w.1 < 5).card :=
-    Finset.card_bij (fun (i : Fin 5) _ => (⟨i.1, by omega⟩ : Fin 15))
-      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
-      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h))
-      (fun w hw => ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
-  rw [← hbij, Finset.card_fin]
-
-private lemma hairyK5Graph6_deg_core {v : Fin 15} (hv : v.1 < 5) :
-    hairyK5Graph6.degree v = 6 := by
-  let coreSet : Finset (Fin 15) := Finset.univ.filter fun w : Fin 15 => w.1 < 5
-  let coreRest : Finset (Fin 15) := coreSet.erase v
-  let l1 : Fin 15 := ⟨v.1 + 5, by omega⟩
-  let l2 : Fin 15 := ⟨v.1 + 10, by omega⟩
-  let leaves : Finset (Fin 15) := {l1, l2}
-  have hnf : hairyK5Graph6.neighborFinset v = coreRest ∪ leaves := by
-    ext w
-    rw [hairyK5Graph6.mem_neighborFinset, Finset.mem_union, Finset.mem_erase,
-      Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
-    change hairyK5Adj6 v w ↔ (w ≠ v ∧ (w ∈ Finset.univ ∧ w.1 < 5)) ∨ (w = l1 ∨ w = l2)
-    constructor
-    · rintro (⟨_, hw5, hne⟩ | ⟨_, hvw⟩ | ⟨hw5, hvu⟩)
-      · exact Or.inl ⟨hne.symm, Finset.mem_univ _, hw5⟩
-      · rcases hvw with h5 | h10
-        · exact Or.inr (Or.inl (Fin.ext h5))
-        · exact Or.inr (Or.inr (Fin.ext h10))
-      · omega
-    · rintro (⟨hne, _, hw5⟩ | rfl | rfl)
-      · exact Or.inl ⟨hv, hw5, hne.symm⟩
-      · exact Or.inr (Or.inl ⟨hv, Or.inl rfl⟩)
-      · exact Or.inr (Or.inl ⟨hv, Or.inr rfl⟩)
-  have hdisj : Disjoint coreRest leaves := Finset.disjoint_left.mpr fun w hw1 hw2 => by
-    have hw5 : w.1 < 5 := (Finset.mem_filter.mp (Finset.mem_erase.mp hw1).2).2
-    simp only [leaves, Finset.mem_insert, Finset.mem_singleton] at hw2
-    rcases hw2 with rfl | rfl <;> dsimp [l1, l2] at hw5 <;> omega
-  have hcore_card : coreRest.card = 4 := by
-    have hv_in : v ∈ coreSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
-    rw [Finset.card_erase_of_mem hv_in, hairyK5Graph6_core_card]
-  have hleaves_card : leaves.card = 2 := by
-    rw [Finset.card_pair (Fin.ne_of_val_ne (by dsimp [l1, l2]; omega))]
-  rw [← hairyK5Graph6.card_neighborFinset_eq_degree, hnf,
-    Finset.card_union_of_disjoint hdisj, hcore_card, hleaves_card]
-
-/-- `H_{3,6}` has maximum degree `≤ 6`. -/
-theorem hairyK5Graph6_maxDegreeLe : MaxDegreeLe hairyK5Graph6 6 := fun v => by
-  by_cases hv : v.1 < 5
-  · rw [hairyK5Graph6_deg_core hv]
-  · rw [hairyK5Graph6_deg_leaf (by omega)]; omega
-
-/-- `H_{3,6}` has exactly `20` edges. -/
-theorem hairyK5Graph6_edges_card : hairyK5Graph6.edgeFinset.card = 20 := by
-  have hs := hairyK5Graph6.sum_degrees_eq_twice_card_edges
-  have hpart : ∑ v : Fin 15, hairyK5Graph6.degree v =
-      (∑ v ∈ Finset.univ.filter (fun w : Fin 15 => w.1 < 5), hairyK5Graph6.degree v) +
-      (∑ v ∈ Finset.univ.filter (fun w : Fin 15 => ¬ w.1 < 5), hairyK5Graph6.degree v) := by
-    rw [Finset.sum_filter_add_sum_filter_not]
-  have hc_sum : (∑ v ∈ Finset.univ.filter (fun w : Fin 15 => w.1 < 5), hairyK5Graph6.degree v) = 30 := by
-    rw [Finset.sum_congr rfl (fun v hv => hairyK5Graph6_deg_core (Finset.mem_filter.mp hv).2),
-      Finset.sum_const, smul_eq_mul, hairyK5Graph6_core_card]
-  have hl_card : (Finset.univ.filter (fun w : Fin 15 => ¬ w.1 < 5)).card = 10 := by
-    have hsplit := Finset.card_filter_add_card_filter_not
-      (s := (Finset.univ : Finset (Fin 15))) (p := fun w : Fin 15 => w.1 < 5)
-    rw [Finset.card_fin, hairyK5Graph6_core_card] at hsplit
-    omega
-  have hl_sum : (∑ v ∈ Finset.univ.filter (fun w : Fin 15 => ¬ w.1 < 5), hairyK5Graph6.degree v) = 10 := by
-    rw [Finset.sum_congr rfl (fun v hv => hairyK5Graph6_deg_leaf (by
-        have := (Finset.mem_filter.mp hv).2; omega)),
-      Finset.sum_const, smul_eq_mul, hl_card, mul_one]
-  omega
-
-/-- The 20-edge set of `H_{3,6}` forms a strong clique of cardinality `20`. -/
-theorem hairyK5Graph6_strongClique :
-    IsStrongClique hairyK5Graph6 hairyK5Graph6.edgeFinset 20 := by
-  refine ⟨by rw [hairyK5Graph6_edges_card], fun e he => (hairyK5Graph6.mem_edgeFinset).mp he, ?_⟩
-  have hcore_ep : ∀ e ∈ hairyK5Graph6.edgeFinset, ∃ x ∈ e, x.1 < 5 := by
-    intro e he
-    obtain ⟨u, v, rfl⟩ := sym2_exists_pair e
-    have hadj : hairyK5Adj6 u v := (hairyK5Graph6.mem_edgeFinset).mp he
-    rcases hadj with ⟨hu, _, _⟩ | ⟨hu, _⟩ | ⟨hv, _⟩
-    · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
-    · exact ⟨u, Sym2.mem_mk_left u v, hu⟩
-    · exact ⟨v, Sym2.mem_mk_right u v, hv⟩
-  intro e₁ he₁ e₂ he₂
-  obtain ⟨x, hx1, hx5⟩ := hcore_ep e₁ he₁
-  obtain ⟨y, hy2, hy5⟩ := hcore_ep e₂ he₂
-  refine ⟨x, y, hx1, hy2, ?_⟩
-  by_cases hxy : x = y
-  · exact Or.inl hxy
-  · exact Or.inr (Or.inl ⟨hx5, hy5, hxy⟩)
-
-/-- `H_{3,6}` is `C₆`-free (`2 ≤ degree` forces vertices into the 5-vertex core). -/
-theorem hairyK5Graph6_c6Free : C6Free hairyK5Graph6 := by
-  rintro ⟨f, hf_inj, hf_adj⟩
-  have hprev : ∀ i : Fin 6, ∃ j₁ j₂ : Fin 6, j₁ ≠ j₂ ∧
-      hairyK5Graph6.Adj (f i) (f j₁) ∧ hairyK5Graph6.Adj (f i) (f j₂) := by
-    intro i
-    let prev : Fin 6 := ⟨(i.1 + 5) % 6, Nat.mod_lt _ (by decide)⟩
-    let next : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩
-    have hpn : prev ≠ next := by fin_cases i <;> decide
-    have hid : (⟨(prev.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = i := by
-      fin_cases i <;> decide
-    refine ⟨prev, next, hpn, ?_, hf_adj i⟩
-    have hp := hf_adj prev
-    rw [hid] at hp
-    exact hp.symm
-  have hcore : ∀ i : Fin 6, (f i).1 < 5 := by
-    intro i
-    obtain ⟨j₁, j₂, hj, ha1, ha2⟩ := hprev i
-    have hdeg2 : 2 ≤ hairyK5Graph6.degree (f i) := by
-      rw [← hairyK5Graph6.card_neighborFinset_eq_degree]
-      refine Finset.one_lt_card.mpr ⟨f j₁, (hairyK5Graph6.mem_neighborFinset _ _).mpr ha1,
-        f j₂, (hairyK5Graph6.mem_neighborFinset _ _).mpr ha2, fun h => hj (hf_inj h)⟩
-    by_contra hge
-    have hdeg1 := hairyK5Graph6_deg_leaf (v := f i) (by omega)
-    omega
-  let g : Fin 6 → Fin 5 := fun i => ⟨(f i).1, hcore i⟩
-  have hg_inj : Function.Injective g := fun i j hij =>
-    hf_inj (Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) hij))
-  have hle := Fintype.card_le_of_injective g hg_inj
-  simp only [Fintype.card_fin] at hle
-  omega
+    have hdeg_sum := SimpleGraph.sum_degrees_eq_twice_card_edges (hairyKDelta k Δ)
+    have hsplit_sum : ∑ v : Fin N, (hairyKDelta k Δ).degree v =
+        ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v + ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v := by
+      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun v : Fin N => v.1 < c)]
+    have hC_sum : ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v = c * Δ := by
+      calc ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v = ∑ _v ∈ Cverts, Δ :=
+            Finset.sum_congr rfl fun v hv => hairyKDelta_degree_core hk hΔ (Finset.mem_filter.mp hv).2
+        _ = Cverts.card * Δ := by simp
+        _ = c * Δ := by rw [hC_card]
+    have hL_sum : ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v = c * (Δ + 2 - 2 * k) := by
+      calc ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v = ∑ _v ∈ Lverts, 1 :=
+            Finset.sum_congr rfl fun v hv =>
+              hairyKDelta_degree_leaf hk hΔ (by have := (Finset.mem_filter.mp hv).2; omega)
+        _ = Lverts.card := by simp
+        _ = c * (Δ + 2 - 2 * k) := hL_card
+    have hcomb : c * Δ + c * (Δ + 2 - 2 * k) = 2 * ((2 * k - 1) * (Δ - k + 1)) := by
+      rw [← Nat.mul_add]
+      have h1 : Δ + (Δ + 2 - 2 * k) = 2 * (Δ - k + 1) := by omega
+      rw [h1, Nat.mul_left_comm c 2 (Δ - k + 1)]
+    have htwo : 2 * (hairyKDelta k Δ).edgeFinset.card = 2 * ((2 * k - 1) * (Δ - k + 1)) :=
+      calc 2 * (hairyKDelta k Δ).edgeFinset.card
+          = ∑ v : Fin N, (hairyKDelta k Δ).degree v := hdeg_sum.symm
+        _ = ∑ v ∈ Cverts, (hairyKDelta k Δ).degree v + ∑ v ∈ Lverts, (hairyKDelta k Δ).degree v :=
+            hsplit_sum
+        _ = c * Δ + c * (Δ + 2 - 2 * k) := by rw [hC_sum, hL_sum]
+        _ = 2 * ((2 * k - 1) * (Δ - k + 1)) := hcomb
+    exact Nat.eq_of_mul_eq_mul_left (by decide) htwo
+  exact ⟨hmax, hC2k, hedges, hstrong, hcard⟩
+
+/-- **Anti-Vacuity & Exact Equality for ALL `k ≥ 3, 5 * k - 2 ≤ Δ`:**
+    Instantiates `KGen.c2kfree_strongClique_le_maxDegree` directly on `hairyKDelta k Δ`. -/
+theorem hairyKDelta_attains_theoremA1 (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) :
+    (hairyKDelta k Δ).edgeFinset.card = (2 * k - 1) * (Δ - k + 1) ∧
+    (hairyKDelta k Δ).edgeFinset.card ≤ (2 * k - 1) * ((hairyKDelta k Δ).maxDegree - k + 1) := by
+  have hs := hairyKDelta_sharp k Δ hk (by omega)
+  have hΔ_max : 5 * k - 2 ≤ (hairyKDelta k Δ).maxDegree := by rw [hs.1]; exact hΔ
+  have hle := c2kfree_strongClique_le_maxDegree (hairyKDelta k Δ) hk hΔ_max hs.2.1
+    (hairyKDelta k Δ).edgeFinset hs.2.2.1 hs.2.2.2.1
+  exact ⟨hs.2.2.2.2, hle⟩
+
+/-- Concrete boundary witness for `k = 3, Δ = 13` (`55` edges, `maxDegree = 13`). -/
+theorem boundary_k3_d13 :
+    (hairyKDelta 3 13).edgeFinset.card = 55 ∧
+    (hairyKDelta 3 13).maxDegree = 13 ∧
+    (hairyKDelta 3 13).edgeFinset.card ≤ 5 * ((hairyKDelta 3 13).maxDegree - 3 + 1) := by
+  have hs := hairyKDelta_sharp 3 13 (by omega) (by omega)
+  have ha := hairyKDelta_attains_theoremA1 3 13 (by omega) (by omega)
+  have h1 : (hairyKDelta 3 13).edgeFinset.card = 55 := ha.1.trans (by decide)
+  have h2 : (hairyKDelta 3 13).maxDegree = 13 := hs.1
+  have h3 : (hairyKDelta 3 13).edgeFinset.card ≤ 5 * ((hairyKDelta 3 13).maxDegree - 3 + 1) := by
+    rw [h1, h2]
+  exact ⟨h1, h2, h3⟩
+
+/-- Concrete boundary witness for `k = 4, Δ = 18` (`105` edges, `maxDegree = 18`). -/
+theorem boundary_k4_d18 :
+    (hairyKDelta 4 18).edgeFinset.card = 105 ∧
+    (hairyKDelta 4 18).maxDegree = 18 ∧
+    (hairyKDelta 4 18).edgeFinset.card ≤ 7 * ((hairyKDelta 4 18).maxDegree - 4 + 1) := by
+  have hs := hairyKDelta_sharp 4 18 (by omega) (by omega)
+  have ha := hairyKDelta_attains_theoremA1 4 18 (by omega) (by omega)
+  have h1 : (hairyKDelta 4 18).edgeFinset.card = 105 := ha.1.trans (by decide)
+  have h2 : (hairyKDelta 4 18).maxDegree = 18 := hs.1
+  have h3 : (hairyKDelta 4 18).edgeFinset.card ≤ 7 * ((hairyKDelta 4 18).maxDegree - 4 + 1) := by
+    rw [h1, h2]
+  exact ⟨h1, h2, h3⟩
+
+/-- Empty-graph (`Fin 0`) non-vacuity check instantiating `c2kfree_strongClique_le_fin`. -/
+theorem empty_graph_nonvacuity (k Δ : ℕ) (hk : 3 ≤ k) (hΔ : 5 * k - 2 ≤ Δ) :
+    (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ ∧
+    (∅ : Finset (Sym2 (Fin 0))).card ≤ (2 * k - 1) * (Δ - k + 1) := by
+  have hdeg : (⊥ : SimpleGraph (Fin 0)).maxDegree ≤ Δ := by
+    rw [SimpleGraph.maxDegree_bot_eq_zero]; omega
+  have hC2k : ¬ ∃ (u : Fin 0) (p : (⊥ : SimpleGraph (Fin 0)).Walk u u),
+      p.IsCycle ∧ p.length = 2 * k := by
+    rintro ⟨u, _⟩; exact Fin.elim0 u
+  have hle := c2kfree_strongClique_le_fin (⊥ : SimpleGraph (Fin 0)) hk hΔ hdeg hC2k
+    ∅ (fun _ h => by simp at h) (fun _ h => by simp at h)
+  exact ⟨hdeg, hle⟩
@@ -192 +346 @@
-end D6
+end KGen
```
<!-- PORT-DIFF-END hairy-k-vs-pr217 -->

## Forward-fix execution record

Executed on bakkie, 2026-12-04 PST / 2026-12-05 UTC. The normal checker
command above exited 0 with this output:

```text
OK target SHA-256: 17/17 exact files
OK cckp-defs: 53 raw diff lines
OK cckp-special: 35 raw diff lines
OK cckp-bipartite: 21 raw diff lines
OK cckp-path: 46 raw diff lines
OK cckp-claims44-45: 53 raw diff lines
OK cckp-claim46: 62 raw diff lines
OK kgen-defs: 70 raw diff lines
OK tutte-berge-easy: 29 raw diff lines
OK tutte-berge: 30 raw diff lines
OK hairy-k-from-pr214: 731 raw diff lines
OK hairy-k-vs-pr217: 517 raw diff lines
PORT DIFF PASS: 11 comparisons; 17 covered modules (16 direct ports, 1 generalization); 16 new modules inventoried; 33 total
```

Negative checks replaced file reads in memory using Python's standard-library
`unittest.mock`; no working-tree Lean files were changed. All 23/23 cases were
rejected: an appended byte-level change in each of the 17 distinct covered
modules; a removed final newline; changed pinned-origin bytes; a missing
origin; a changed recorded diff; an unexpected module in the inventory; and
a newline moved between adjacent split files with their concatenation unchanged.
These check the port-diff tool's failure paths, not Lean theorem tamper tests.
The latter are separately attributed to the Neon crossed review.
