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

This is the counting reduction behind the claim that exact linear-extension counting is not fixed-parameter tractable in the treedepth of the Hasse diagram, even together with the height, unless FPT = W[1]. Lean proves the reduction for every finite graph and every number of colors. It also proves the reduction of Fellows et al. from Multicolored Clique to Equitable Coloring, with treedepth at most the number of colors plus three, and derives the corollary relative to an abstract cost model:

```lean
import MathProofs.HasseTreedepth

open HasseTreedepth in
example {W : Type} [Fintype W] [LinearOrder W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {k : ℕ} (col : W → Fin k) (hk : k ≠ 1) :
    (MultiClique G col ↔ ∃ c : Fellows.EVert G col → Fin (2 * k ^ 3 + 4 * k ^ 2),
        Equitable (Fellows.eqGraph G col) c) ∧
      TreedepthLE (Fellows.eqGraph G col).Adj (2 * k ^ 3 + 4 * k ^ 2 + 3) :=
  ⟨Fellows.multiClique_iff_equitable G col hk, Fellows.treedepthLE_eqGraph G col⟩

open HasseTreedepth Param in
example (M : CostModel) (W1 : ParamProblem → Prop)
    (hW1 : ∀ P, W1 P → Nonempty (FPTReduction M P mcc)) (hbuild : BuildsQueries M)
    (hcount : FPTComputable M posets fun P : Poset => P.code.count) :
    ∀ P, W1 P → FPT M P :=
  fpt_of_w1 M W1 hW1 hbuild hcount
```

The two unproved inputs of the corollary are the hypotheses `hW1`, the cited W[1]-hardness of Multicolored Clique when `W1` is W[1], and `hbuild`, the running time of the construction. The laws of the cost model are fields of `CostModel`, and no concrete machine model is built ([verification](../../VERIFY-191.md#remaining-gaps)).

## Definitions and quantifiers

* **Equitable coloring** ([Padding.lean](../MathProofs/HasseTreedepth/Padding.lean)). `Equitable G c` says that `c : V → Fin r` is proper for the Mathlib `SimpleGraph` `G` and that any two of the `r` color classes differ in size by at most one. Empty classes are allowed.
* **Linear extensions** ([Extensions.lean](../MathProofs/HasseTreedepth/Extensions.lean)). `extCount lt S` counts the lists that contain every element of `S` exactly once and never place `b` before `a` when `lt a b` (`mem_exts`).
* **Treedepth** ([Treedepth.lean](../MathProofs/HasseTreedepth/Treedepth.lean)). An `ElimForest X adj d` is a rooted forest given by parent pointers and depths, with roots at depth one and every child one deeper than its parent, so every depth is at most `d`, in which the two ends of every edge are ancestor and descendant. `TreedepthLE adj d` asserts that one exists. This is the usual closure definition of treedepth.
* **Hasse diagram and height.** `HasseAdj lt x y` holds when one of `x`, `y` covers the other. `HeightLE lt h` says that every finite set of pairwise comparable elements has at most `h` elements.
* **The posets** ([Main.lean](../MathProofs/HasseTreedepth/Main.lean)). `RedPoset G r p` is the gadget `Elem` of [Gadget.lean](../MathProofs/HasseTreedepth/Gadget.lean) built on `G` plus a clique on `q = padCount n r < r` new vertices, with class size `s = padClass n r` and all ordered adjacent pairs as edges. `redLt G r p` is the transitive closure of the 25 generating relations `Gen`. These match, one for one, the `Arc` constructors of the research note's `TreedepthActualGadget.lean`, with the leaf families of its `TreedepthGadgetSize.lean`. The construction does not use an elimination forest. `redBase G r` is the window base `D`, and `cutoff D = (32 (D + 1))^4`.
* **The source problems** ([ColoringProblems.lean](../MathProofs/HasseTreedepth/ColoringProblems.lean)). `MultiClique G col`: a clique with exactly one vertex of each class of `col : V → Fin k`. `NumberListColorable H L h`: a proper list coloring that uses every color `c` exactly `h c` times. `ListEquitable H L`: a proper list coloring whose classes, over all colors, differ by at most one. `EquitableAtMost H r`: the question of Fellows et al., a proper coloring with at most `r` colors in which the classes of the used colors differ by at most one.
* **Cost models and FPT** ([Parameterized.lean](../MathProofs/HasseTreedepth/Parameterized.lean)). `CostModel` has a predicate `Runs f t` ("`f` is computable within `t a` steps on input `a`") and its closure laws as fields: monotonicity, composition, pairing, constant-time projections and negation, mapping over a list, linear-time disjunction of a list, and divisibility in time polynomial in the bit lengths. `FPT M P` asks for a decision procedure with `Runs` time at most `f (param x) * (size x + 1)^e`, where `f` is an arbitrary function; its computability is not tracked. `FPTReduction` is an FPT many-one reduction, and `TTReduction` an FPT truth-table reduction with FPT-many queries of bounded parameter and FPT-bounded size and a polynomial-time combining function.
* **The problems of the corollary** ([Hardness.lean](../MathProofs/HasseTreedepth/Hardness.lean)). A `PosetCode` is a Boolean matrix on `Fin N`, and a `Poset` is a code of a strict order. `count`, `td` and `height` are its number of linear extensions, the least treedepth of its Hasse diagram and its height. `mcc` is Multicolored Clique on Boolean adjacency matrices with parameter `k` and size `n + k`. `divExt` asks whether `p` divides `e(P)`, with parameter `td + height` and size `N + p`. `posets` and `posetsTd` are posets with the parameter `td + height` or `td`. `BuildsQueries M` says that a function with FPT running time in `M` returns, for every instance, the queries of `mccQueries` up to relabeling the elements of each poset (`QueryEquiv`).

The [audit](../HasseTreedepthAudit.lean) restates the headline with `Equitable` and `cutoff` written out. It checks the definitions of linear extensions, treedepth, Hasse adjacency and height by `Iff.rfl` or `rfl`, and shows that an edgeless graph has treedepth at most one. It restates the reduction of Fellows et al. with `r = 2k^3 + 4k^2` written out, and the corollary with its counting hypothesis written out. It checks `MultiClique`, `EquitableAtMost`, `FPT`, `mcc`, the poset codes and `IsPoset` by `Iff.rfl` or `rfl`. It builds a cost model to show that the laws are consistent, and sweeps the axioms of every project declaration.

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
| §1. Proof of Corollary 1.2: Fellows et al., Theorem 3 | [SelectionGadget.lean](../MathProofs/HasseTreedepth/SelectionGadget.lean): gadget trees of height two; with the helper targets, a coloring that meets all targets selects one gadget per group (`numberList_iff`), and the gadget forest has treedepth at most three. [CliqueGadget.lean](../MathProofs/HasseTreedepth/CliqueGadget.lean): darts as gadgets, channel colors, numbers and targets; `multiClique_iff_numberList` for `k ≠ 1`. |
| §1. Proof of Corollary 1.2: Fellows et al., Theorem 4 | [ListEquitable.lean](../MathProofs/HasseTreedepth/ListEquitable.lean): padding (`numberList_iff_listEquitable`), the clique on the colors (`listEquitable_iff_equitable`) and treedepth at most `|C| + d` (`treedepthLE_listJoin_pad`). [FellowsReduction.lean](../MathProofs/HasseTreedepth/FellowsReduction.lean): `multiClique_iff_equitable`, `equitable_iff_equitableAtMost`, `treedepthLE_eqGraph` (`r + 3`) and `card_eVert_le`. |
| §1. Corollary 1.2 | [Parameterized.lean](../MathProofs/HasseTreedepth/Parameterized.lean): FPT is closed under FPT many-one and truth-table reductions (`FPTReduction.fpt`, `TTReduction.fpt`). [Hardness.lean](../MathProofs/HasseTreedepth/Hardness.lean): counting decides divisibility (`divExt_fpt`), the queries decide Multicolored Clique (`mccQueries_correct`), the reduction (`mccReduction`), and `fpt_of_w1`, `fpt_of_w1_td`. |

## Source and scope

The [research note](../../research/reports/2026-11-29-hasse-treedepth-hardness/README.md) takes the equivalence "equitable coloring iff some query prime does not divide the count" from Claims 14–15 of Eiben, Ganian, Kangas and Ordyniak (ESA 2016) for their uncompressed construction and transfers it to the compressed poset. Its Lean files check supporting lemmas around that black box. Here the equivalence is proved directly for the compressed poset, without that black box. The modular bookkeeping follows the gap-by-gap structure of the original argument.

The reduction of Fellows et al. is formalized from their construction (*Inform. Comput.* 209 (2011), §2.2) with five repairs, listed in the module docs of [CliqueGadget.lean](../MathProofs/HasseTreedepth/CliqueGadget.lean) and [ListEquitable.lean](../MathProofs/HasseTreedepth/ListEquitable.lean) and in §6 of the paper. Their gadgets also serve their own class through colors that do not exist, so the grandchild count and one target change. Their numbers exceed `Z0` when `n = 2`. Every group uses its own number of edges instead of equal sizes from `k!` copies. The case `k = 1` is excluded. The padding to List Equitable Coloring uses class size `|V|` and an extra vertex with an empty list.

Outside the Lean statement: the W[1]-hardness of Multicolored Clique (Fellows, Hermelin, Rosamond and Vialette, *Theoret. Comput. Sci.* 410 (2009)), which `fpt_of_w1` takes as the hypothesis `hW1`; the running time of building the queries, the hypothesis `BuildsQueries`; a concrete machine model satisfying the laws of `CostModel`; a definition of W[1] itself, which is the parameter `W1`; and the dimension corollary through Joret et al.
