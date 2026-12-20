# Counting linear extensions near Hasse star forests

[Paper](../../preprints/hasse-star-forest-linear-extensions/paper.pdf) · [Verification](../../VERIFY-194.md) · [Research record](../../research/reports/2026-11-29-hasse-star-forest-hardness/README.md) · [Audit](../HasseStarForestAudit.lean) · [Entry modules](../MathProofs/HasseStarForest/OraclePolytope.lean), [OracleResidue.lean](../MathProofs/HasseStarForest/OracleResidue.lean), [StanleyIdentity.lean](../MathProofs/HasseStarForest/StanleyIdentity.lean)

```lean
import MathProofs.HasseStarForest.OracleResidue

example {K : ℕ} {E : Type*} [DecidableEq E] [Fintype E]
    (src : E → Fin K) (dst : E → Option (Fin K)) (d : E → ℕ) (T : ℤ) (p : ℕ)
    (D : Fin K → ℕ)
    (hD : ∀ i, (D i : ℤ) =
      IntervalStarConstruction.pad (p : ℤ) T (IntervalStarOracleSize.beta dst d) i.val)
    (hfwd : HasseStarForest.Cut.Forward src dst) :
    HasseStarForest.OrderedIntegral.orderedMoment
        (HasseStarForest.ItemPolynomial.oraclePoly ℚ src dst d D)
      = HasseStarForest.SignedFilter.signedSum src dst d T p :=
  HasseStarForest.ItemPolynomial.orderedMoment_oraclePoly src dst d T p D hD hfwd
```

[PR #194](https://github.com/derekblair/math-proofs/pull/194) carries a written reduction from exact multicolored clique counting to exact linear-extension counting whose query posets have a Hasse diagram that is a disjoint union of stars after deleting $O(k^2)$ anchors. The reduction is not a Lean theorem. The library checks its **analytic step** unconditionally: the evaluation of the order-polytope volume by Fubini's theorem, Stanley's identity for every finite poset, and the statement for the number of linear extensions, without hypotheses. The local lemmas of the combinatorial half are checked; the half itself is written.

## Definitions and quantifiers

An **item** is an element of a finite type `E` with a start anchor `src e : Fin K`, an optional end anchor `dst e : Option (Fin K)` (`none` is the virtual cap $1$) and a positive size `d e : ℕ`. `Cut.Forward src dst` says every item points to a later anchor or to the cap. The **oracle poset** `IntervalStarOracleSize.Oracle p T dst d` is `IntervalStarHasse.Node K E (starLeaves d) (dummyLeaves p T dst d)`: `K` anchors in a chain, one root per item with `d e - 1` private predecessors below it, and `pad p T (beta dst d) t` padding labels below anchor `t`. Its order `OracleResidue.oracleLe` is the reflexive-transitive closure of the generator relation; it is a partial order for forward items (`OracleResidue.oracleLe_partialOrder`).

The **oracle polynomial** `ItemPolynomial.oraclePoly ℚ src dst d D` is $(\prod_t x_t^{D_t})\prod_e(x_{j_e}^{d_e}-x_{i_e}^{d_e})$ with $x_{K+1}=1$. Its **ordered moment** `OrderedIntegral.orderedMoment` is the exact rational that the ordered simplex assigns to each monomial, $\prod_t(t+1+\sum_{i\le t}a_i)^{-1}$, summed over the support with coefficients; it equals the iterated integral of the polynomial over $\{0<x_1<\cdots<x_K<1\}$ (`OrderedIntegral.iterIntegral_eval`, `iterIntegral_eval_cast`).

The **signed sum** `SignedFilter.signedSum src dst d T p` is $\sum_S(-1)^{|S|}\prod_t\bigl((t+1)p+(L_t(S)-T)\bigr)^{-1}$ over all subsets of items, with `Cut.cutLoad src dst d S (t+1)` the load of $S$ across the cut behind anchor $t$. The **signed count** `SignedFilter.signedCount src dst d T` is $\sum_S[\forall t,\ L_t(S)=T]\,(-1)^{|S|}$. A rational with denominator coprime to $p$ **reduces** to `z : ZMod p` when it is $a/b$ with `z = a b⁻¹` (`IntervalPrimeFilter.Reduces`); the value is unique.

`OracleResidue.extensionCount src dst d T p` is `Nat.card (LinearExtensions (Oracle p T dst d) (oracleLe …))`, the number of order-preserving bijections of the oracle poset with `Fin (Fintype.card …)`.

The **order polytope** `OrderPolytope.orderPolytope X r` of a finite relation `r` is the set of `x : X → ℝ` with `0 ≤ x v ≤ 1` for every label and `x u ≤ x v` whenever `r u v`; it is compact, so its indicator is integrable and its volume is the integral of that indicator (`OrderPolytope.volume_orderPolytope`). `OracleResidue.sizeProduct d` is `∏ e, (d e : ℚ)` and `OracleResidue.oracleVolume src dst d T p` is `oracleMoment / sizeProduct`. `VolumeIdentity V` is `V * sizeProduct = oracleMoment` and `StanleyIdentity V` is `(extensionCount : ℚ) = (n! : ℚ) * V`; both are proved for `V = oracleVolume`. A **labelling** of a finite poset `X` is a bijection `X ≃ Fin (Fintype.card X)`; its **chamber** `StanleyIdentity.chamber f` is the set of valuations whose coordinates do not decrease along `f`.

## Proof map

| Paper | Lean proof |
|---|---|
| §1. Stars remain after deleting the anchors | [IntervalStarHasse.deletedHasse_exact](../MathProofs/HasseStarForest/IntervalStarHasse.lean): the cover relations among non-anchors are exactly the private predecessor–root pairs. |
| §2. The expansion of the product | [ItemPolynomial.oraclePoly_expand](../MathProofs/HasseStarForest/ItemPolynomial.lean), from `prod_sub_expand` (any commutative ring) and `prod_pieces` (each subset's term is one monomial `termExp S`). |
| §2. The prefix exponent is $\beta_t+L_t(S)$ | `ItemPolynomial.prefixSum_termExp`, from `sum_indExp` (one forward item contributes once at its end anchor and once more at its start anchor if selected and crossing). |
| §2. The padding makes the denominator $tp+(L_t(S)-T)$ | `ItemPolynomial.cast_prefix_padded`, from `IntervalStarConstruction.prefix_pad` and `ItemPolynomial.sum_Iic_eq_sum_range`. |
| §2, Theorem A | `ItemPolynomial.orderedMoment_oraclePoly`: `orderedMoment_mono`, `orderedMoment_const_mul`, `orderedMoment_sum` and `monoDen_padded`. |
| §2, Theorem B | [SignedFilter.signedSum_reduces](../MathProofs/HasseStarForest/SignedFilter.lean), from `IntervalPrimeFilter.normalizedWeightedRange` applied to the actual cut loads. |
| §2. Conserving selections | [Cut.exact_load_iff](../MathProofs/HasseStarForest/Cut.lean): constant load `T` on every cut ↔ supply `T` at the first node and conservation at every internal node. |
| §2, Theorem C | [IntervalStarOracleSize](../MathProofs/HasseStarForest/IntervalStarOracleSize.lean): `exactOracleCard`, `factorialValue`, `factorialUnit`; `OracleResidue.dummyLeaves_pad`, `pad_nonneg_of_prime_bound`, `oracleCard_band` supply its hypotheses from the prime bound. |
| §2, Theorem D | `OracleResidue.normalizedMoment_reduces`. |
| §1. The volume of the order polytope (Fubini) | [OraclePolytope](../MathProofs/HasseStarForest/OraclePolytope.lean): `oracleSplit` reads a valuation of the nodes by kind of node and preserves Lebesgue measure (`measurePreserving_oracleSplit`); `oracleRegion` is the image of the order polytope, a fibered product of intervals (`oracleSplit_image`, from `mem_orderPolytope_iff` and `anchor_chain`); `integral_indicator_oraclePolytope` integrates out the padding labels (`integral_pad`), the private predecessors (`integral_pred`) and the roots (`integral_root`), each step the Fubini lemma `FiberedIntegral.integral_fibProd_fiber` and `integral_prod_pi`, and leaves `FiberedIntegral.integral_orderedSimplex`: the Lebesgue integral over the ordered simplex is the iterated interval integral. `OracleResidue.volume_oraclePolytope` is the volume of the order polytope of the oracle poset, `oracleVolume`; `OracleResidue.volumeIdentity` is the volume identity. The polytope itself is `OrderPolytope.orderPolytope` (`isCompact_orderPolytope`, `volume_orderPolytope`). |
| §2, Theorem S (Stanley's identity) | [StanleyIdentity](../MathProofs/HasseStarForest/StanleyIdentity.lean): `volume_hyperplane` (a hyperplane of coinciding coordinates is a proper subspace of the finite-dimensional space of valuations, `Measure.addHaar_submodule`); `eq_id_of_monotone` (a monotone bijection of `Fin n` onto itself is the identity); `chamber` of a labelling is the pullback of the ordered simplex under the measure-preserving change of coordinates `along f`, so `volume_chamber` gives `1/n!` from `FiberedIntegral.volume_orderedSimplex`; `chamber_subset_orderPolytope` and `exists_chamber_mem` (rank the labels by the value of the point, ties broken by a labelling from `LinearExtension`, from Szpilrajn's theorem) give `orderPolytope_eq_iUnion_biUnion`; `chamber_inter_subset` (two distinct labellings meet in a hyperplane) and `measure_biUnion_finset_of_pairwise_null` add the volumes: `volume_orderPolytope_eq`, and `oracle_stanleyIdentity` for the oracle poset. |
| §2, Theorem E | `StanleyIdentity.oracleResidue` and `oracleResidue_zmod`, without hypotheses; `OracleResidue.extensionCount_residue_of_stanley` and `extensionCount_zmod_of_stanley` carry the conditional form. The volume identity is `OracleResidue.volumeIdentity`. |
| §2. The smallest fixture | The [audit](../HasseStarForestAudit.lean): `fixture_signedSum` ($1/20$), `fixture_signedCount` ($-1$), `fixture_card` (5), `fixture_moment`, `fixture_normalized` ($120=5\cdot24$), `fixture_volume` (the order polytope of the fixture has volume $1/20$), `fixture_extensionCount` ($3!=6$, from Theorem S and that volume). |
| §3. Local lemmas of the hardness encoding | [SerialFlowConservation](../MathProofs/HasseStarForest/SerialFlowConservation.lean): `injector_normal_form`, `residual_exists_unique`, `pair_role_one_of_pointwise`, `color_selector_one`, `color_roles_extract`; [SelectableFlowMoments.encoded_moments_constant](../MathProofs/HasseStarForest/SelectableFlowMoments.lean). |
| §3. Completeness of the normal form | [IntervalFactorClique.weighted_count](../MathProofs/HasseStarForest/IntervalFactorClique.lean). |
| §3. The #W[P] upper bound | [FiniteFieldQuadrature](../MathProofs/HasseStarForest/FiniteFieldQuadrature.lean): `finiteFieldQuadrature`, `tensorQuadrature`, `mvPolynomialQuadrature`. |

## Source and scope

The [research record](../../research/reports/2026-11-29-hasse-star-forest-hardness/README.md) is kept unchanged as provenance. Its nine Lean files are mirrored under `lean/MathProofs/HasseStarForest/` with library imports, without their `#print axioms` lines; `Cut`, `SignedFilter`, `OrderedIntegral`, `FiberedIntegral`, `OrderPolytope`, `ItemPolynomial`, `OraclePolytope`, `OracleResidue` and `StanleyIdentity` are new. Its five Python replays are exact rational arithmetic and computation, not certified by the kernel, and supply no premise.

Not formalized: the bijection between conserving subsets and multicolored cliques; the parameter bounds, the prime search and the Chinese remainder reconstruction; the completeness reduction and the #W[P] upper bound. The analytic side is formalized end to end without hypotheses: the Fubini evaluation of the volume of the constructed polytope as the iterated integral of the oracle polynomial over $\prod d$ (`OraclePolytope`) and Stanley's identity (`StanleyIdentity`). The size factor is the product $\prod d$, not the sum: the first version of Theorem E in the paper, the README and `VolumeIdentity` carried $\sum d$ and two hypotheses, which the smallest fixture, with one unit item, cannot distinguish. The record's description of Eiben–Ganian–Kangas–Ordyniak as a decision lower bound is corrected in the paper and in [VERIFY-194.md](../../VERIFY-194.md): that work proves the fixed-parameter intractability of counting by cover-graph treewidth from a decision problem and poses the #W[1]-hardness sharpening as a question. No priority is claimed.
