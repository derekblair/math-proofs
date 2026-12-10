# PR #312: first-hand Lean and paper verification

**Verdict: FAIL at the headline verified-proof + PDF bar.**

The three dossier Lean files all build successfully from fresh state; all 29 theorem axiom audits pass; the paper PDF compiles and renders. The failure is statement coverage: the headline original-graph fractional-domination result and full rational parameter segment have no corresponding Lean theorem. The checked alternative graph is a substantial **component result**, not a formal proof of every claim in the headline theorem. Producing a paper does not close that gap.

## Identity and scope

- PR: #312, “Realize the 2/3 Vizing packing-parameter barrier”.
- Verified head: `ef8632e15303bc641e62d245dc7f50002b50c457`; base stated in the brief: `master`.
- Worktree: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-312`.
- Dossier: `research/reports/vizing-packing-parameter-barrier/`.
- Task date: December 9, 2026, America/Los_Angeles. UTC completion time appears below.
- Read: `README.md` and `HierarchyAndFormalProof.md`; there is no file literally named `PROOF.md` in this dossier. All three dossier `.lean` files were inspected and rebuilt.

### Exact informal claims

`README.md:6-19` claims that for every integer k >= 3 its original connected finite split graph F_k satisfies

    gamma(F_k) = k, rho(F_k) = 1, rho^{ {2} }(F_k) = k, gamma_f(F_k) = k/2.

Here rho is the maximum size of a set with pairwise disjoint closed neighborhoods, rho^{ {2} } is the maximum total nonnegative integer vertex weight whose sum in every closed neighborhood is at most 2, and gamma_f is fractional domination. It further claims that every rational 0 < p <= 1/3 has a finite graph G with

    rho(G)/gamma(G) = p,
    rho^{ {2} }(G)/(2 gamma(G)) = 1/2,
    gamma_f(G)/gamma(G) = 1/2.

The prose also claims rational approximation for irrational p, a connected 108-vertex F_4, and exact multicover equality gamma^{ {m} }(H) = m gamma_f(H) on specified disjoint unions (`README.md:19,42,44`). None of these additional graph constructions, additivity/limit steps, fractional equalities, or multicover assertions is stated as a Lean theorem here.

`HierarchyAndFormalProof.md:13-19` claims for k >= 3, r >= 2, 2r <= k+1 that the original incidence family generalized to F_{k,r} has gamma = k, rho = 1, gamma_f = k/r, and, for every natural m,

    rho^{ {m} }(F_{k,r}) = k floor(m/r) + floor(2k (m mod r)/(k+1)).

The graph reduction and attaining cyclic witnesses remain written mathematics, explicitly disclosed at `HierarchyAndFormalProof.md:41`.

### Exact formal scope and fidelity

1. **Alternative graph: verified core component.** In `VizingRealization.lean:10-23`, O = Fin(k-1) x Bool, L = Fin k disjoint-union O, C = L x L x O, and V = L disjoint-union C. Leaves form an independent set, centers form a clique, and the center (a,b,o) sees the set {a,b,o}. The concrete theorem `realizes_barrier` (`:296-306`) has only k >= 3 as its explicit hypothesis. It provides both witnesses and universal bounds for exact domination k, integer 1-packing 1, and integer 2-packing k. It contains no fractional-domination claim. `graph` (`:309-318`) is a finite simple graph, and `near_iff_closed` (`:320-325`) proves that the relation used in the invariant definitions is equality or graph adjacency. Thus the integer statements have the intended closed-neighborhood semantics, with no vacuous premise. Reflexivity bounds each integer 1-packing weight by 1, so this packing agrees with ordinary disjoint-closed-neighborhood packing. Connectedness and the split partition are transparent from the construction/pair-intersection lemma, but are not separately packaged as named graph-property theorems.
2. **Different graph from the headline.** `HierarchyAndFormalProof.md:9` correctly distinguishes this alternative from the original F_k. The alternative has 3k-2 leaves and 2(k-1)(3k-2)^2 centers, hence 610 vertices at k=4, not the original 108. These cardinality evaluations are manual consequences of the displayed types, not additional audited Lean declarations. The alternative does not supply the original fractional equality. Indeed, manually, weight 1/3 on its leaves is a fractional packing, giving gamma_f >= (3k-2)/3 > k/2 for k >= 3 by weak duality. This observation is not claimed as a new Lean theorem.
3. **Integer optimization: verified arithmetic component.** `VizingHierarchy.maximum_bound` (`:63-75`) proves, for natural k,r,L,M with 2 <= r and 2r <= k+1,

       top(k,r,L) + out(k,M)
         <= k floor((L+M)/r) + out(k,(L+M) mod r),
       top(k,r,L) = k floor(L/r) + (L mod r),
       out(k,M) = floor(2kM/(k+1)).

   This is a genuine universal upper bound. It is not the graph's exact packing formula: no graph-incidence reduction, packing optimum, or cyclic graph witness occurs in this file.
4. **Small arithmetic lemmas: verified, limited scope.** `VizingBarrier.coverLower` (`VizingPackingBarrier.lean:6`) simply returns its hypothesis t+u >= k. `outsideAtMostThree` (`:7-13`) actually concludes s <= k from k >= 3 and s(k+1) <= 4k. `mixedAtMostTwo` (`:14-16`) actually concludes t+o <= k and assumes the decisive mixed-support disjunction, as well as the individual bounds. `fractionalFeasibility` (`:17`) only proves k >= 3 implies 4 <= k+1. `gammaMix` (`:18-21`) is only the arithmetic identity (a-r)q+r(q+1)=b from b=qa+r and r <= a; it does not construct a disjoint union or prove additivity of invariants.
5. **Headline coverage failure.** There is no Lean statement for the original F_k with all four claimed values, every rational p with all three normalized ratios, the irrational limiting assertion, the exact multicover assertion, or the generalized graph hierarchy. Successful checks of the core and arithmetic components do not establish those stronger statements. The documents expressly disclaim proving Vizing's conjecture or attaining a Cartesian-product domination ratio of 2/3; this verification and paper preserve that boundary. Novelty is not certified.

The exact elaborated principal statements appear in the audit output below.

## Clean build and pin evidence

The repository pin is `lean/lean-toolchain`, not the stale version prose in the README or the dossier's historical reproduction paragraph:

    leanprover/lean4:v4.35.0

The installed pinned compiler reported:

    Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)

Mathlib is pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679` by both `lean/lakefile.lean` and `lean/lake-manifest.json`. Existing cached oleans were used read-only. No Mathlib rebuild, dependency fetch, installation, source modification, or toolchain change occurred.

Before any build, a Python cleanup enumerated the entire worktree for artifacts named after each dossier module (`.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.trace`) and unlinked matching artifacts. **None existed**, so zero stale artifacts required removal. Output paths were in a newly created temporary directory, and each output `.olean` was also explicitly unlinked with `missing_ok=True` immediately before its build. Thus all three module artifacts were fresh; no dossier artifact was imported from another lane/cache. The only imported cache contains the pinned dependencies. These three modules have no mutual imports.

All nine cache package HEADs were compared against the manifest using `git -C <cache-package> rev-parse HEAD`; every command exited 0 and every revision matched:

| Package | Verified revision |
| --- | --- |
| mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| plausible | `dfa4f38190d07c37e315953e08b90fe2d95b3c24` |
| LeanSearchClient | `d6b4c7be5be75ec4917c873ac50c756dc1436372` |
| importGraph | `a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93` |
| proofwidgets | `df72b022e558978a1c50264cfc4d7fec86fa8e04` |
| aesop | `4a174c490d8707121c4a9290800489f105d85e07` |
| Qq | `dce0ad79c486cb1fb504af04f953c3466b0c6db8` |
| batteries | `66e469188fe07963e5cf666c7d4433f45b8131c5` |
| Cli | `c24fe6078c630e89b489bffe59b3e20ac30d12c8` |

The exact build working directory was:

```text
/home/derekblair/projects/math/math-proofs/worktrees/math-verify-312/research/reports/vizing-packing-parameter-barrier
```

The compiler subprocess environment set `LEAN_PATH` to this exact value (the remaining environment was inherited):

```text
/home/derekblair/lean-cache/mathlib-56a00585/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/Qq/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/aesop/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/batteries/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/importGraph/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/mathlib/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/plausible/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/proofwidgets/.lake/build/lib/lean
```

Exact compiler commands and exit codes:

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -o /tmp/math-verify-312-k_ow0njj/VizingHierarchy.olean VizingHierarchy.lean
```

Exit **0**; elapsed 26.066 s; fresh output 465,728 bytes.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -o /tmp/math-verify-312-k_ow0njj/VizingPackingBarrier.olean VizingPackingBarrier.lean
```

Exit **0**; elapsed 5.413 s; fresh output 107,000 bytes.

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -o /tmp/math-verify-312-k_ow0njj/VizingRealization.olean VizingRealization.lean
```

Exit **0**; elapsed 37.542 s; fresh output 807,536 bytes.

The build runner itself was `python3 /tmp/math-verify-312-k_ow0njj/run_module.py <source-name>` for each of the three source names; each runner exited 0. Raw logs, runner, source hashes, metadata, and machine-readable results are in `/tmp/math-verify-312-k_ow0njj/`. Essential evidence is embedded here so the report does not depend on retaining `/tmp`.

| Source | SHA-256 of unchanged verified source |
| --- | --- |
| `VizingHierarchy.lean` | `8fc7e7fe78aac4e9b98090f371e34637676c9fc0866029629ad6b67f1661d6f1` |
| `VizingPackingBarrier.lean` | `87d8e764b4c8f283192e7d9a194da4cf3f5c50a6d4d52fb581f81d364aa9e547` |
| `VizingRealization.lean` | `c8af874efa277dca429896711fc1c58b81ab46ef3e0a44bf61af8bd38bdcd75f` |

### Full build stdout/stderr

There were six warnings: two deprecations in `VizingHierarchy.lean:48,57`, unused simp arguments in `VizingRealization.lean:113,115`, and two tactic-style warnings at `VizingRealization.lean:223`. None is an admitted-proof warning. All stderr streams were empty.

**VizingHierarchy.lean**

```text
VizingHierarchy.lean:48:8: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
VizingHierarchy.lean:57:8: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
'VizingHierarchy.maximum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**VizingPackingBarrier.lean**

```text
'VizingBarrier.outsideAtMostThree' depends on axioms: [propext, Quot.sound]
'VizingBarrier.mixedAtMostTwo' depends on axioms: [propext, Quot.sound]
```

**VizingRealization.lean**

```text
VizingRealization.lean:113:41: warning: This simp argument is unused:
  near

Hint: Omit it from the simp argument list.
  [apply] simp [center, leaves]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
VizingRealization.lean:115:50: warning: This simp argument is unused:
  near

Hint: Omit it from the simp argument list.
  [apply] simp [center, leaves]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
VizingRealization.lean:223:46: warning: Used `tac1 <;> tac2` where `(tac1; tac2)` would suffice

Note: This linter can be disabled with `set_option linter.unnecessarySeqFocus false`
VizingRealization.lean:223:46: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
'VizingRealization.realizes_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.near_iff_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Forbidden-token and axiom checks

From the dossier directory, the exact source scan was:

```sh
rg -n '\b(sorry|admit|native_decide|axiom)\b' --glob '*.lean' .
```

Exit **1** means no matches: stdout and stderr were empty. Counts: **sorry 0; admit 0; native_decide 0; axiom declarations 0**. This scan includes all text, not merely executable code.

Build output scan:

```sh
rg -n '\b(sorry|admit|native_decide|sorryAx)\b' /tmp/math-verify-312-k_ow0njj/VizingHierarchy.build.log /tmp/math-verify-312-k_ow0njj/VizingPackingBarrier.build.log /tmp/math-verify-312-k_ow0njj/VizingRealization.build.log
```

Exit **1**, zero matches, empty stdout/stderr. No admitted-proof warnings or `sorryAx` were present.

The audit imported only the three newly generated modules and printed axioms for **every one of the 29 theorem declarations**, including all main results. The exact audit source was:

```lean
import VizingHierarchy
import VizingPackingBarrier
import VizingRealization
#print axioms VizingHierarchy.out_add_lower
#print axioms VizingHierarchy.out_add_upper
#print axioms VizingHierarchy.out_add_r
#print axioms VizingHierarchy.top_add_r
#print axioms VizingHierarchy.smallM
#print axioms VizingHierarchy.maximum_bound
#print axioms VizingBarrier.coverLower
#print axioms VizingBarrier.outsideAtMostThree
#print axioms VizingBarrier.mixedAtMostTwo
#print axioms VizingBarrier.fractionalFeasibility
#print axioms VizingBarrier.gammaMix
#print axioms VizingRealization.special_card
#print axioms VizingRealization.leaf_card_le
#print axioms VizingRealization.gamma_lower
#print axioms VizingRealization.gamma_upper
#print axioms VizingRealization.all_near_pair
#print axioms VizingRealization.common_triple
#print axioms VizingRealization.near_refl
#print axioms VizingRealization.near_symm
#print axioms VizingRealization.pair_weight
#print axioms VizingRealization.triple_weight
#print axioms VizingRealization.vertex_weight
#print axioms VizingRealization.packing_one_upper
#print axioms VizingRealization.packing_two_upper
#print axioms VizingRealization.special_sum
#print axioms VizingRealization.special_indicator_packing
#print axioms VizingRealization.packing_one_witness
#print axioms VizingRealization.realizes_barrier
#print axioms VizingRealization.near_iff_closed
#check VizingRealization.realizes_barrier
#check VizingRealization.near_iff_closed
#check VizingHierarchy.maximum_bound
#check VizingBarrier.coverLower
#check VizingBarrier.outsideAtMostThree
#check VizingBarrier.mixedAtMostTwo
#check VizingBarrier.fractionalFeasibility
#check VizingBarrier.gammaMix

```

Audit working directory: `/tmp/math-verify-312-k_ow0njj`.

Audit `LEAN_PATH`:

```text
/tmp/math-verify-312-k_ow0njj:/home/derekblair/lean-cache/mathlib-56a00585/packages/LeanSearchClient/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/Qq/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/aesop/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/batteries/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/importGraph/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/mathlib/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/plausible/.lake/build/lib/lean:/home/derekblair/lean-cache/mathlib-56a00585/packages/proofwidgets/.lake/build/lib/lean
```

Exact command:

```sh
/home/derekblair/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean /tmp/math-verify-312-k_ow0njj/Audit312.lean
```

Exit **0**, elapsed 6.381 s, stderr empty. Every dependency set is a subset of `propext`, `Classical.choice`, `Quot.sound`; `coverLower` uses no axioms. Full output, including elaborated statement checks:

```text
'VizingHierarchy.out_add_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingHierarchy.out_add_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingHierarchy.out_add_r' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingHierarchy.top_add_r' depends on axioms: [propext, Quot.sound]
'VizingHierarchy.smallM' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingHierarchy.maximum_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingBarrier.coverLower' does not depend on any axioms
'VizingBarrier.outsideAtMostThree' depends on axioms: [propext, Quot.sound]
'VizingBarrier.mixedAtMostTwo' depends on axioms: [propext, Quot.sound]
'VizingBarrier.fractionalFeasibility' depends on axioms: [propext, Quot.sound]
'VizingBarrier.gammaMix' depends on axioms: [propext, Quot.sound]
'VizingRealization.special_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.leaf_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.gamma_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.gamma_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.all_near_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.common_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.near_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.near_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.pair_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.triple_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.vertex_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.packing_one_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.packing_two_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.special_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.special_indicator_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.packing_one_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.realizes_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'VizingRealization.near_iff_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
VizingRealization.realizes_barrier (k : ℕ) (hk : 3 ≤ k) :
  (∃ D, D.card = k ∧ VizingRealization.dominates D) ∧
    (∀ (D : Finset (VizingRealization.V k)), VizingRealization.dominates D → k ≤ D.card) ∧
      (∃ w, VizingRealization.packing 1 w ∧ ∑ v, w v = 1) ∧
        (∀ (w : VizingRealization.V k → ℕ), VizingRealization.packing 1 w → ∑ v, w v ≤ 1) ∧
          (∃ w, VizingRealization.packing 2 w ∧ ∑ v, w v = k) ∧
            ∀ (w : VizingRealization.V k → ℕ), VizingRealization.packing 2 w → ∑ v, w v ≤ k
VizingRealization.near_iff_closed {k : ℕ} (v w : VizingRealization.V k) :
  VizingRealization.near v w ↔ v = w ∨ (VizingRealization.graph k).Adj v w
VizingHierarchy.maximum_bound (k r L M : ℕ) (hr : 2 ≤ r) (hk : 2 * r ≤ k + 1) :
  VizingHierarchy.top k r L + VizingHierarchy.out k M ≤ k * ((L + M) / r) + VizingHierarchy.out k ((L + M) % r)
VizingBarrier.coverLower (k t u : ℕ) (h : t + u ≥ k) : k ≤ t + u
VizingBarrier.outsideAtMostThree (k s : ℕ) (hk : 3 ≤ k) (h : s * (k + 1) ≤ 4 * k) : s ≤ k
VizingBarrier.mixedAtMostTwo (k t o : ℕ) (hk : 3 ≤ k) (hT : t ≤ k) (h : o = 0 ∨ t = 0 ∨ t + o ≤ 2) (hout : o ≤ k) :
  t + o ≤ k
VizingBarrier.fractionalFeasibility (k : ℕ) (hk : 3 ≤ k) : 4 ≤ k + 1
VizingBarrier.gammaMix (a b q r : ℕ) (h : b = q * a + r) (hr : r ≤ a) : (a - r) * q + r * (q + 1) = b

```

## Paper PDF

The paper is deliberately titled and scoped as a formalized core and arithmetic components. It includes author **Derek Blair**, an exact-scope abstract, the checked graph theorem and proof outline, the checked arithmetic bound, a separately labeled account of the broader written claims, verification results, and the dossier's references. It does not present the larger headline as end-to-end Lean-verified.

- TeX source: `research/reports/vizing-packing-parameter-barrier/paper.tex`.
- PDF path: `research/reports/vizing-packing-parameter-barrier/paper.pdf`.
- Absolute PDF path: `/home/derekblair/projects/math/math-proofs/worktrees/math-verify-312/research/reports/vizing-packing-parameter-barrier/paper.pdf`.
- Pages: **5**, US Letter (612 x 792 pt).
- File size: **74,607 bytes**.
- SHA-256: `8fae40b639ca61efb1cc681574cc2952492b73674be8290d9a408d3d872bd837`.

The ordinary PATH entry for Tectonic was a broken symlink. Local runtime discovery located the already installed binary at `/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic`; `--version` exited 0 and reported **Tectonic 0.17.0**. No installation was needed. Compilation used only already cached TeX resources.

Final compilation command, from the worktree root:

```sh
/home/derekblair/.cache/codex-runtimes/codex-primary-runtime/dependencies/native/tectonic/tectonic --only-cached --keep-logs --outdir /tmp/math-verify-312-k_ow0njj/tex research/reports/vizing-packing-parameter-barrier/paper.tex
```

Exit **0**. The resulting `/tmp/math-verify-312-k_ow0njj/tex/paper.pdf` was copied to the dossier. Final logs are in that temporary `tex/` directory. Final TeX log: no overfull/underfull boxes or TeX errors. The engine printed existing system Fontconfig configuration warnings; these did not prevent compilation or correct page rendering. An earlier draft's small overfull line was corrected and the final PDF recompiled. A subsequent content check made the mixed-support hypothesis k >= 3 explicit, made the hierarchy hypotheses explicit, and clarified the two warnings at one tactic expression; the final PDF reflects those fixes.

Render and artifact checks, all from the worktree root:

```sh
pdftoppm -r 110 -png research/reports/vizing-packing-parameter-barrier/paper.pdf /tmp/math-verify-312-k_ow0njj/render/paper
pdftotext -layout research/reports/vizing-packing-parameter-barrier/paper.pdf /tmp/math-verify-312-k_ow0njj/render/paper.txt
pdfinfo research/reports/vizing-packing-parameter-barrier/paper.pdf
sha256sum research/reports/vizing-packing-parameter-barrier/paper.pdf
```

Each command exited **0**. All five final PNG pages were opened and visually inspected: legible mathematical symbols, no clipping, overlap, missing-glyph boxes, or blank pages; clean margins, page numbering, theorem statements, table, and references. Text extraction also succeeded. This is a real rendered PDF, not merely a renamed text file.

`pdfinfo` output:

```text
Creator:         LaTeX with hyperref
Producer:        xdvipdfmx (0.1)
CreationDate:    Wed Dec  9 16:21:44 2026 PST
Custom Metadata: no
Metadata Stream: no
Tagged:          no
UserProperties:  no
Suspects:        no
Form:            none
JavaScript:      no
Pages:           5
Encrypted:       no
Page size:       612 x 792 pts (letter)
Page rot:        0
File size:       74607 bytes
Optimized:       no
PDF version:     1.5
```


## Disk and final worktree state

Free space before the builds: 1,489,079,377,920 bytes. Minimum sampled across preparation and completed module builds: 1,489,079,377,920 bytes. Free space at report completion: 1,489,051,295,744 bytes. Each build/audit used a conservative 110,000,000,000-byte guard; the volume remained far above the brief's 100 GB stopping floor.

Files created by this task, all uncommitted in the dossier:

- `research/reports/vizing-packing-parameter-barrier/paper.tex`
- `research/reports/vizing-packing-parameter-barrier/paper.pdf`
- `research/reports/vizing-packing-parameter-barrier/VERIFY-312.md`

No existing tracked file was changed. The pre-existing untracked `BRIEF.md` and `launch-codex-lane.sh` were preserved. Temporary build/audit/render files are under `/tmp`; no home-root files were created. No branch switch, commit, push, PR creation/merge, or comment occurred. JavaScript replay counts in the existing dossier are historical and were not re-certified; finite replays cannot supply the missing universal Lean statements.

The headline bar remains **FAIL solely for the stated formal coverage gaps**, despite successful clean module builds, standard-only axioms, and an actual rendered paper PDF.

UTC completion: 2026-12-10T00:22:25+00:00
