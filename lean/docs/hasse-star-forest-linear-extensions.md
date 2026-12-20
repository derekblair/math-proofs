# Counting linear extensions near Hasse star forests

[Paper](../../preprints/hasse-star-forest-linear-extensions/paper.pdf) · [Verification](../../VERIFY-194.md) · [Research record](../../research/reports/2026-11-29-hasse-star-forest-hardness/README.md) · [Audit](../HasseStarForestAudit.lean) · [Entry modules](../MathProofs/HasseStarForest/OraclePolytope.lean), [OracleResidue.lean](../MathProofs/HasseStarForest/OracleResidue.lean), [StanleyIdentity.lean](../MathProofs/HasseStarForest/StanleyIdentity.lean), [CliqueNetworkBijection.lean](../MathProofs/HasseStarForest/CliqueNetworkBijection.lean), [CliqueNetworkResidue.lean](../MathProofs/HasseStarForest/CliqueNetworkResidue.lean)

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

[PR #194](https://github.com/derekblair/math-proofs/pull/194) carries a written reduction from exact multicolored clique counting to exact linear-extension counting whose query posets have a Hasse diagram that is a disjoint union of stars after deleting $O(k^2)$ anchors. The reduction is not a Lean theorem. The library checks its **analytic step** unconditionally: the evaluation of the order-polytope volume by Fubini's theorem, Stanley's identity for every finite poset, and the statement for the number of linear extensions, without hypotheses. It also checks the **combinatorial half**: the network of the reduction, the bijection between its conserving subsets and the multicolored cliques, their fixed size, the signed count, and the residue of the number of linear extensions of the network's query poset in terms of the cliques. The parameter bounds, the prime search and the reconstruction are written.

```lean
import MathProofs.HasseStarForest.CliqueNetworkResidue

example {k : ℕ} {G : PartiteGraph k} (net : Network k G) :
    SignedFilter.signedCount net.src net.dst net.d net.T
      = (-1 : ℤ) ^ (4 * net.m + k + 1) * (PartiteClique.mcliqueCount G : ℤ) :=
  CliqueNetwork.signedCount_eq net

example {k : ℕ} {G : PartiteGraph k} (net : Network k G) {p : ℕ} [Fact p.Prime]
    (hU : 1 ≤ net.U) (hKp : 1 + 2 * net.m + k < p)
    (hp : net.T + 1 + ∑ e ∈ Finset.univ, ((net.d e : ℕ) : ℤ) < (p : ℤ)) :
    ∃ u : ℕ,
      (Fintype.card (Oracle p net.T net.dst net.d)).factorial = p ^ (1 + 2 * net.m + k) * u ∧
      ((u : ℕ) : ZMod p) ≠ 0 ∧
      ((OracleResidue.extensionCount net.src net.dst net.d net.T p : ℕ) : ZMod p)
        = (((Nat.factorial (1 + 2 * net.m + k) * (∏ e, net.d e) : ℕ) : ZMod p))⁻¹ *
            ((u : ℕ) : ZMod p) *
            ((((-1 : ℤ) ^ (4 * net.m + k + 1) * (mcliqueCount G : ℤ) : ℤ) : ZMod p)) :=
  CliqueNetwork.extensionCount_residue_zmod net hU hKp hp
```

## Definitions and quantifiers

An **item** is an element of a finite type `E` with a start anchor `src e : Fin K`, an optional end anchor `dst e : Option (Fin K)` (`none` is the virtual cap $1$) and a positive size `d e : ℕ`. `Cut.Forward src dst` says every item points to a later anchor or to the cap. The **oracle poset** `IntervalStarOracleSize.Oracle p T dst d` is `IntervalStarHasse.Node K E (starLeaves d) (dummyLeaves p T dst d)`: `K` anchors in a chain, one root per item with `d e - 1` private predecessors below it, and `pad p T (beta dst d) t` padding labels below anchor `t`. Its order `OracleResidue.oracleLe` is the reflexive-transitive closure of the generator relation; it is a partial order for forward items (`OracleResidue.oracleLe_partialOrder`).

The **oracle polynomial** `ItemPolynomial.oraclePoly ℚ src dst d D` is $(\prod_t x_t^{D_t})\prod_e(x_{j_e}^{d_e}-x_{i_e}^{d_e})$ with $x_{K+1}=1$. Its **ordered moment** `OrderedIntegral.orderedMoment` is the exact rational that the ordered simplex assigns to each monomial, $\prod_t(t+1+\sum_{i\le t}a_i)^{-1}$, summed over the support with coefficients; it equals the iterated integral of the polynomial over $\{0<x_1<\cdots<x_K<1\}$ (`OrderedIntegral.iterIntegral_eval`, `iterIntegral_eval_cast`).

The **signed sum** `SignedFilter.signedSum src dst d T p` is $\sum_S(-1)^{|S|}\prod_t\bigl((t+1)p+(L_t(S)-T)\bigr)^{-1}$ over all subsets of items, with `Cut.cutLoad src dst d S (t+1)` the load of $S$ across the cut behind anchor $t$. The **signed count** `SignedFilter.signedCount src dst d T` is $\sum_S[\forall t,\ L_t(S)=T]\,(-1)^{|S|}$. A rational with denominator coprime to $p$ **reduces** to `z : ZMod p` when it is $a/b$ with `z = a b⁻¹` (`IntervalPrimeFilter.Reduces`); the value is unique.

`OracleResidue.extensionCount src dst d T p` is `Nat.card (LinearExtensions (Oracle p T dst d) (oracleLe …))`, the number of order-preserving bijections of the oracle poset with `Fin (Fintype.card …)`.

The **order polytope** `OrderPolytope.orderPolytope X r` of a finite relation `r` is the set of `x : X → ℝ` with `0 ≤ x v ≤ 1` for every label and `x u ≤ x v` whenever `r u v`; it is compact, so its indicator is integrable and its volume is the integral of that indicator (`OrderPolytope.volume_orderPolytope`). `OracleResidue.sizeProduct d` is `∏ e, (d e : ℚ)` and `OracleResidue.oracleVolume src dst d T p` is `oracleMoment / sizeProduct`. `VolumeIdentity V` is `V * sizeProduct = oracleMoment` and `StanleyIdentity V` is `(extensionCount : ℚ) = (n! : ℚ) * V`; both are proved for `V = oracleVolume`. A **labelling** of a finite poset `X` is a bijection `X ≃ Fin (Fintype.card X)`; its **chamber** `StanleyIdentity.chamber f` is the set of valuations whose coordinates do not decrease along `f`.

A **$k$-partite graph** `PartiteClique.PartiteGraph k` has finite color classes `V i`, `i : Fin k`, a positive `code i x : ℕ` on each class, injective on the class and at most `N`, and an edge set `edgeSet i j` between any two classes. `PartiteClique.IsMClique G v` says that `(v i, v j)` is an edge for all `i < j`; `PartiteClique.mcliques G` is the finset of these `v : ∀ i, G.V i` and `PartiteClique.mcliqueCount G` their number. `Pair k` is the type of color pairs `(i, j)` with `i < j`.

The **network** is `CliqueNetwork.Network k G`: a `Shape` with `m` injectors, an enumeration `ord : Fin m ≃ Pair k` of the color pairs, a carry range `[0, U]` and `2 ≤ k`, and the radices `B`, `C`, `H`, `W` with `k * N ^ 2 < B`, `k * Amax < C`, `m * (1 + C) * Amax ≤ U`, `2 * m + 2 < H`, `2 * (∑ a, # (Edge a)) + 2 < H` and `∑ e, payload e < W`, where `Amax = B * N + N ^ 2`. An `Item` is `source`, `edge a xy` (a real edge of the pair of injector `a`), `carry a q` (`q : Fin (U + 1)`), `left a x` and `right a y` (a candidate of either color of that pair) or `sel i x` (a candidate of color `i`); `src` and `dst` send it from the source to injector `1`, from an injector to its pair node or the next injector, from a pair node to a color node, and from a color node to the cap. `tag` and `payload` are those of the record, `net.d e = W * tag e + payload e`, `net.T = W * (H + 2 * m) + U`, and `CliqueNetwork.Conserves net S` says that the load of `S` is `net.T` on each of the `1 + 2 * m + k` cuts. For a multicolored clique `v`, `CliqueNetwork.subsetOf net v hv` is the source item, for every injector its edge `(v (leftC a), v (rightC a))`, its carry of label `residual net v (a + 1) = U - ∑_{i ≤ a} edgePayN net v i` and its two candidates, and the `k` selectors `sel i (v i)`.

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
| §3. The network | [PartiteClique](../MathProofs/HasseStarForest/PartiteClique.lean): `PartiteGraph`, `IsMClique`, `mcliques`, `mcliqueCount`, `card_pair`. [CliqueNetwork](../MathProofs/HasseStarForest/CliqueNetwork.lean): `Shape`, `Item`, `tag`, `payload`, `src`, `dst`, `forward` (every item points to a later anchor or the cap); `sum_leave_inj`, `sum_enter_succ`, `sum_leave_pair`, `sum_enter_pair`, `sum_leave_col`, `sum_enter_col`, `outflow_eq` and `inflow_eq` write the size leaving or entering a node through the items of `S` as sums over the item families. |
| §3, Theorem G | [CliqueNetworkBijection](../MathProofs/HasseStarForest/CliqueNetworkBijection.lean): `conserve_out_zero` and `conserve_node` (from `Cut.exact_load_iff`); `injector_nf` (each injector passes one real edge and one carry, the residual of the record; from `injector_normal_form` and `residual_exists_unique`, with `U_lt_W` and `payload_family_lt` bounding the payloads); `pair_nf` (the pair node passes the edge to its two endpoints; from `pair_role_one_of_pointwise`, with `split_d` separating tag and payload and `hC` giving `2 * Amax < C`); `color_nf` (the color node selects one vertex carrying the code of every endpoint it receives; from `color_selector_one` and `color_roles_extract`); `conserves_eq_subsetOf` (the vertices form a multicolored clique and `S` is their subset); `subsetOf_conserves`, `subsetOf_injective`, `conserves_iff`, `card_subsetOf`, `card_conserves` (every conserving subset has `4 * m + k + 1` items). |
| §3, Theorem H | `CliqueNetwork.signedCount_eq`: `Finset.sum_nbij` from the multicolored cliques to the conserving subsets (`conserves_iff`, `mem_conservingSet`, `subsetOf_injective`), the sign constant by `card_conserves`. |
| §3, Theorem I | [CliqueNetworkResidue](../MathProofs/HasseStarForest/CliqueNetworkResidue.lean): `d_pos`, `forward`, `T_le_sinkMass` (the carries out of the last injector end at the cap and weigh `(U + 1) * W * H + U * (U + 1) / 2`), `sinkMass_lt`; `extensionCount_residue_zmod` and `extensionCount_residue` apply `StanleyIdentity.oracleResidue_zmod` and `oracleResidue` and rewrite with Theorem H. |
| §3. The smallest network | The audit: `fxG`, `fxNet` (two colors, one vertex each, `B = 3`, `C = 9`, `U = 40`, `H = 5`, `W = 1000`, every inequality of the record decided), `fixture_mcliqueCount` (1), `fixture_network_signedCount` ($-1$, from Theorem H, not by enumerating $2^{47}$ subsets), `fixture_network_sizes` ($T + 1 + \sum d = 226021$, decided), `fixture_prime`, and Theorem I for `p = 1000003`. |
| §3. Completeness of the normal form | [IntervalFactorClique.weighted_count](../MathProofs/HasseStarForest/IntervalFactorClique.lean). |
| §3. The #W[P] upper bound | [FiniteFieldQuadrature](../MathProofs/HasseStarForest/FiniteFieldQuadrature.lean): `finiteFieldQuadrature`, `tensorQuadrature`, `mvPolynomialQuadrature`. |

## Source and scope

The [research record](../../research/reports/2026-11-29-hasse-star-forest-hardness/README.md) is kept unchanged as provenance. Its nine Lean files are mirrored under `lean/MathProofs/HasseStarForest/` with library imports, without their `#print axioms` lines; `Cut`, `SignedFilter`, `OrderedIntegral`, `FiberedIntegral`, `OrderPolytope`, `ItemPolynomial`, `OraclePolytope`, `OracleResidue`, `StanleyIdentity`, `PartiteClique`, `CliqueNetwork`, `CliqueNetworkBijection` and `CliqueNetworkResidue` are new. Its five Python replays are exact rational arithmetic and computation, not certified by the kernel, and supply no premise.

Formalized, without hypotheses: the analytic side end to end — the Fubini evaluation of the volume of the constructed polytope as the iterated integral of the oracle polynomial over $\prod d$ (`OraclePolytope`), Stanley's identity (`StanleyIdentity`) and the residue of the count of linear extensions — and the combinatorial side — the network of the reduction and the bijection between its conserving subsets and the multicolored cliques, of `4m + k + 1` items each, the signed count `(-1)^(4m + k + 1)` times their number, and Theorem E for every network (`CliqueNetworkBijection`, `CliqueNetworkResidue`). Not formalized: the parameter bounds, the prime search and the Chinese remainder reconstruction; the passage from $k$-cliques to multicolored cliques (the factor $k!$ of the record); the completeness reduction and the #W[P] upper bound. The size factor is the product $\prod d$, not the sum: the first version of Theorem E in the paper, the README and `VolumeIdentity` carried $\sum d$ and two hypotheses, which the smallest fixture, with one unit item, cannot distinguish. The record's description of Eiben–Ganian–Kangas–Ordyniak as a decision lower bound is corrected in the paper and in [VERIFY-194.md](../../VERIFY-194.md): that work proves the fixed-parameter intractability of counting by cover-graph treewidth from a decision problem and poses the #W[1]-hardness sharpening as a question. No priority is claimed.
