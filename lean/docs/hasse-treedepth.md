# Hasse treedepth and counting linear extensions

[Paper](../../preprints/hasse-treedepth-hardness/paper.pdf) · [Verification](../../VERIFY-191.md) · [Lean entry point](../MathProofs/HasseTreedepth.lean) · [Audit](../HasseTreedepthAudit.lean) · [Research note](../../research/reports/2026-11-29-hasse-treedepth-hardness/README.md)

```lean
import MathProofs.HasseTreedepth

open HasseTreedepth Finset in
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r d : ℕ) (hr : 0 < r) (hd : TreedepthLE G.Adj d) :
    ((∃ c : V → Fin r, Equitable G c) ↔
        ∃ p : ℕ, p.Prime ∧ redBase G r < p ∧ p ≤ cutoff (redBase G r) ∧
          ¬ p ∣ extCount (redLt G r p) (univ : Finset (RedPoset G r p))) ∧
      redBase G r ≤ (Fintype.card V + r + 1) ^ 4 ∧
      ∀ p : ℕ, IsStrictOrder (RedPoset G r p) (redLt G r p) ∧
        TreedepthLE (HasseAdj (redLt G r p)) (r * max d (r - 1) + 2 * r + 6) ∧
        HeightLE (redLt G r p) (3 * r + 9) ∧
        Fintype.card (RedPoset G r p) ≤ (Fintype.card V + r + 2) ^ 4 * (p + 1) :=
  hasseTreedepth_reduction G r hr hd
```

This is the counting reduction behind the claim that exact linear-extension counting is not fixed-parameter tractable in the treedepth of the Hasse diagram, even together with the height, unless FPT = W[1]. Lean proves the reduction for every finite graph and every number of colors. The W[1]-hardness of Equitable Coloring by treedepth plus the number of colors, and the complexity-class definitions, are not formalized ([verification](../../VERIFY-191.md#remaining-gaps)).

## Definitions and quantifiers

* **Equitable coloring** ([Padding.lean](../MathProofs/HasseTreedepth/Padding.lean)). `Equitable G c` says that `c : V → Fin r` is proper for the Mathlib `SimpleGraph` `G` and that any two of the `r` color classes differ in size by at most one. Empty classes are allowed.
* **Linear extensions** ([Extensions.lean](../MathProofs/HasseTreedepth/Extensions.lean)). `extCount lt S` counts the lists that contain every element of `S` exactly once and never place `b` before `a` when `lt a b` (`mem_exts`).
* **Treedepth** ([Treedepth.lean](../MathProofs/HasseTreedepth/Treedepth.lean)). An `ElimForest X adj d` is a rooted forest given by parent pointers and depths, with roots at depth one and every child one deeper than its parent, so every depth is at most `d`, in which the two ends of every edge are ancestor and descendant. `TreedepthLE adj d` asserts that one exists. This is the usual closure definition of treedepth.
* **Hasse diagram and height.** `HasseAdj lt x y` holds when one of `x`, `y` covers the other. `HeightLE lt h` says that every finite set of pairwise comparable elements has at most `h` elements.
* **The posets** ([Main.lean](../MathProofs/HasseTreedepth/Main.lean)). `RedPoset G r p` is the gadget `Elem` of [Gadget.lean](../MathProofs/HasseTreedepth/Gadget.lean) built on `G` plus a clique on `q = padCount n r < r` new vertices, with class size `s = padClass n r` and all ordered adjacent pairs as edges. `redLt G r p` is the transitive closure of the 25 generating relations `Gen`. These match, one for one, the `Arc` constructors of the research note's `TreedepthActualGadget.lean`, with the leaf families of its `TreedepthGadgetSize.lean`. The construction does not use an elimination forest. `redBase G r` is the window base `D`, and `cutoff D = (32 (D + 1))^4`.

The [audit](../HasseTreedepthAudit.lean) restates the headline with `Equitable` and `cutoff` written out. It checks the definitions of linear extensions, treedepth, Hasse adjacency and height by `Iff.rfl` or `rfl`, shows that an edgeless graph has treedepth at most one, and sweeps the axioms of every project declaration.

## Proof map

| Paper | Lean proof |
|---|---|
| §2. Padding | [Padding.lean](../MathProofs/HasseTreedepth/Padding.lean): `exists_equitable_iff` gives deficient colors to the clique and, conversely, deletes it. `class_bounds` and `card_deficient` count the classes of sizes `s - 1` and `s`. `treedepthLE_pad` hangs the clique as a path. |
| §2. The poset | [Gadget.lean](../MathProofs/HasseTreedepth/Gadget.lean): elements, the generators `Gen`, the order `prec = TransGen Gen`, and the explicit description `prec_iff` through levels `down`/`up` and local relations `Loc`. `IsStrictOrder` instance. |
| §3. Lemma 3.1, separated blocks modulo `p` | [Extensions.lean](../MathProofs/HasseTreedepth/Extensions.lean): unions of separated and stacked sets, antichains, cuts, `prime_dvd_extCount_of_stick`. [Modular.lean](../MathProofs/HasseTreedepth/Modular.lean): Lucas residue `choose_stick_mod`, `extCount_blocks_mod`, `sum_split_mod`. |
| §3. Gaps | [Gaps.lean](../MathProofs/HasseTreedepth/Gaps.lean) cuts every extension at the anchors (`extCount_rem`). [Pieces.lean](../MathProofs/HasseTreedepth/Pieces.lean) gives the sticks, stalks and petal families of one gap. |
| §3. Color, vertex and edge gaps | [ColorLevel.lean](../MathProofs/HasseTreedepth/ColorLevel.lean) `color_level`; [StalkLevels.lean](../MathProofs/HasseTreedepth/StalkLevels.lean) `vertex_level`, `edge_level`. |
| §3. Residue (Theorem 3.2) | [Petals.lean](../MathProofs/HasseTreedepth/Petals.lean) defines `petalSum`. [Residue.lean](../MathProofs/HasseTreedepth/Residue.lean) `extCount_residue`: `e(P') ≡ residueFactor · petalSum (mod p)`. `good_compat_iff` turns the surviving placements into balanced proper colorings. |
| §3. Prime window (Lemma 3.3) and part (a) | [Primes.lean](../MathProofs/HasseTreedepth/Primes.lean) `exists_prime_not_dvd`, ported from the note's `TreedepthPrimeExistence.lean`. [Reduction.lean](../MathProofs/HasseTreedepth/Reduction.lean) `exists_coloring_iff_exists_prime`. |
| §4. Cover-graph treedepth | [Treedepth.lean](../MathProofs/HasseTreedepth/Treedepth.lean) `gen_of_covers`: a cover of a transitive closure is a generator. [GadgetForest.lean](../MathProofs/HasseTreedepth/GadgetForest.lean) `gadgetForest`, `treedepthLE_hasse`: depth `r d + 2 r + 6`. |
| §5. Height and size | [Height.lean](../MathProofs/HasseTreedepth/Height.lean) `heightLE_gadget`: a strictly monotone rank with values at most `3 r + 8`. [Main.lean](../MathProofs/HasseTreedepth/Main.lean) `card_redPoset_le`. |
| §1. Theorem 1.1 | [Main.lean](../MathProofs/HasseTreedepth/Main.lean) `hasseTreedepth_reduction`, with `treedepthLE_redLt`, `heightLE_redLt`, `redBase_le` and `card_redPoset_le`. |

## Source and scope

The [research note](../../research/reports/2026-11-29-hasse-treedepth-hardness/README.md) takes the equivalence "equitable coloring iff some query prime does not divide the count" from Claims 14–15 of Eiben, Ganian, Kangas and Ordyniak (ESA 2016) for their uncompressed construction and transfers it to the compressed poset. Its Lean files check supporting lemmas around that black box. Here the equivalence is proved directly for the compressed poset, without that black box. The modular bookkeeping follows the gap-by-gap structure of the original argument.

Outside the Lean statement: the W[1]-hardness of Equitable Coloring parameterized by treedepth plus the number of colors, which comes from the reduction of Fellows et al. (its output is a forest of height-two trees joined to a clique on the colors, so its treedepth is at most the number of colors plus three); the definitions of FPT, W[1] and FPT Turing reductions; the polynomial running time of building the posets and listing the primes; and the dimension corollary through Joret et al.
