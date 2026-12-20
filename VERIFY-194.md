# PR #194 · #W[1]-hardness of counting linear extensions near Hasse star forests

**PARTIAL.** The PR's headline is a written reduction, not a Lean theorem: exact counting of linear extensions is #W[1]-hard under FPT Turing reductions for posets whose Hasse graph is a disjoint union of stars and isolated vertices once $O(k^2)$ supplied anchors are deleted. No pass makes that reduction a Lean theorem. Its **analytic step is checked end to end, unconditionally, for every finite item set**: the ordered-simplex moment of the oracle polynomial equals the signed sum over item subsets (A), $K!\,p^K$ times that sum reduces modulo $p$ to the signed number of conserving subsets (B), the oracle poset has $n=Kp-T+S$ labels with $n!=p^Ku$, $u$ a unit (C), $K!\,n!$ times the moment reduces to $u$ times the signed count (D), the order polytope of the oracle poset has volume equal to the ordered moment over $\prod d$ (F, Fubini's theorem), Stanley's identity $e(P)=n!\,V(\mathcal O(P))$ holds for every finite poset (S), and the one-query residue of the number of linear extensions itself (E) holds with no hypothesis. **Third pass, 20 December 2026: the combinatorial half is checked too.** The network of §1 of the record is defined in Lean from a $k$-partite graph, with the tags, payloads and radices of the record; a subset of its items conserves if and only if it is the subset of a multicolored clique, of $4m+k+1$ items (G); the signed count is $(-1)^{4m+k+1}$ times the number of multicolored cliques (H); and the hypotheses of Theorem E hold for every network, so the number of linear extensions of its query poset is, modulo $p$, $(K!\prod d)^{-1}u$ times that signed count (I). **What remains written, not checked:** the parameter bounds, the prime search and the Chinese remainder reconstruction, hence the hardness by Hasse feedback vertex number, treedepth and treewidth; the passage from $k$-cliques to multicolored cliques (the factor $k!$ of the record); the completeness of the interval-star normal form; and the #W[P] upper bound. **Audit finding of the second pass, kept:** the first pass's Theorem E and its Lean hypothesis `VolumeIdentity` carried $\sum d$ where the factor is $\prod d$; each item's root integral contributes $1/d_e$. The smallest fixture has one unit item and cannot distinguish the two. Corrected in Lean, the paper, the README and the proof map. The record was read end to end in the first pass and no error was found in it on paper.

[Paper](preprints/hasse-star-forest-linear-extensions/paper.pdf) · [TeX](preprints/hasse-star-forest-linear-extensions/paper.tex) · [Lean proof map](lean/docs/hasse-star-forest-linear-extensions.md) · [Entry modules](lean/MathProofs/HasseStarForest/StanleyIdentity.lean), [OracleResidue.lean](lean/MathProofs/HasseStarForest/OracleResidue.lean), [CliqueNetworkBijection.lean](lean/MathProofs/HasseStarForest/CliqueNetworkBijection.lean), [CliqueNetworkResidue.lean](lean/MathProofs/HasseStarForest/CliqueNetworkResidue.lean) · [Audit](lean/HasseStarForestAudit.lean) · [Original record](research/reports/2026-11-29-hasse-star-forest-hardness/README.md)

## What the kernel checked
An item is an element of a finite type `E` with a start anchor `src e : Fin K`, an optional end anchor `dst e : Option (Fin K)` (`none` is the virtual cap $1$) and a size `d e : ℕ`. `Cut.Forward src dst` says every item points to a later anchor or to the cap. `Cut.cutLoad src dst d S t` is the total size of the items of `S` that cross the cut behind anchor $t-1$. The oracle poset is `IntervalStarOracleSize.Oracle p T dst d`: $K$ anchors in a chain, one root per item with `d e - 1` private predecessors, and `pad p T (beta dst d) t` padding labels below anchor $t$.

```lean
-- A. OrderedIntegral.orderedMoment (ItemPolynomial.oraclePoly ℚ src dst d D)
--      = SignedFilter.signedSum src dst d T p
ItemPolynomial.orderedMoment_oraclePoly (src dst d T p D)
    (hD : ∀ i, (D i : ℤ) = pad (p : ℤ) T (beta dst d) i.val) (hfwd : Cut.Forward src dst)

-- B. Reduces p (K! * p ^ K * signedSum src dst d T p) (signedCount src dst d T)
SignedFilter.signedSum_reduces (src dst d T) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hp : T + 1 + ∑ e, ((d e : ℕ) : ℤ) < (p : ℤ))

-- C. card (Oracle p T dst d) = K * p - T + sinkMass dst d;  padicValNat p n! = K;
--    ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0
IntervalStarOracleSize.exactOracleCard, .factorialValue, .factorialUnit

-- D. ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
--      Reduces p (K! * (n! : ℚ) * orderedMoment (oraclePoly ℚ src dst d (dummy labels)))
--        ((u : ZMod p) * signedCount src dst d T)
OracleResidue.normalizedMoment_reduces (src dst d T p) [Fact p.Prime]
    (hpT : 0 ≤ T) (hKp : K < p) (hK : 0 < K) (hp) (hd : ∀ e, 0 < d e) (hfwd)
    (hlo : T ≤ sinkMass dst d) (hhi : sinkMass dst d < T + (p : ℤ))

-- F. (volume (orderPolytope (oracleLe src dst (starLeaves d) (dummyLeaves p T dst d)))).toReal
--      = ((oracleVolume src dst d T p : ℚ) : ℝ),
--    where oracleVolume = oracleMoment / sizeProduct,  sizeProduct d := ∏ e, (d e : ℚ)
OracleResidue.volume_oraclePolytope (src dst d T p) (hd : ∀ e, 0 < d e) (hfwd)
OracleResidue.volumeIdentity (src dst d T p) (hd : ∀ e, 0 < d e)
    : VolumeIdentity src dst d T p (oracleVolume src dst d T p)
--    VolumeIdentity src dst d T p V  :=  V * sizeProduct d = oracleMoment src dst d T p

-- S. For every finite poset (Stanley's identity):
--    (volume (orderPolytope X (· ≤ ·))).toReal = Nat.card (LinearExtensions X (· ≤ ·)) / (card X)!
StanleyIdentity.volume_orderPolytope_eq (X) [PartialOrder X]
StanleyIdentity.oracle_stanleyIdentity (src dst d T p) (hd : ∀ e, 0 < d e) (hfwd)
    : StanleyIdentity src dst d T p (oracleVolume src dst d T p)

-- E, unconditional.
--    StanleyIdentity src dst d T p V  :=  (extensionCount src dst d T p : ℚ) = (n! : ℚ) * V
StanleyIdentity.oracleResidue (src dst d T p) [Fact p.Prime] …
    : ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      Reduces p (K! * (sizeProduct d : ℚ) * ((extensionCount src dst d T p : ℕ) : ℚ))
        ((u : ZMod p) * signedCount src dst d T)
StanleyIdentity.oracleResidue_zmod (src dst d T p) [Fact p.Prime] …
    : ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
      ((extensionCount src dst d T p : ℕ) : ZMod p) = ((K! * (∏ e, d e : ℕ) : ZMod p))⁻¹ * u * signedCount

-- G, H, I, third pass.  For a network net : CliqueNetwork.Network k G of a k-partite graph G,
--      with K = 1 + 2m + k, T = W(H + 2m) + U, items of size W * tag + payload (the record).
-- G. Conserves net S ↔ ∃ (v : ∀ i, G.V i) (hv : IsMClique G v), subsetOf net v hv = S
CliqueNetwork.conserves_iff (net) {S}
CliqueNetwork.card_conserves (net) {S} (h : Conserves net S) : S.card = 4 * net.m + k + 1

-- H. signedCount net.src net.dst net.d net.T = (-1) ^ (4m + k + 1) * mcliqueCount G
CliqueNetwork.signedCount_eq (net)

-- I. ∃ u, n! = p ^ K * u ∧ (u : ZMod p) ≠ 0 ∧
--      extensionCount ≡ (K! * (∏ e, net.d e : ℕ))⁻¹ * u * ((-1) ^ (4m + k + 1) * mcliqueCount G)   (ZMod p)
CliqueNetwork.extensionCount_residue_zmod (net) [Fact p.Prime] (hU : 1 ≤ net.U) (hKp : K < p)
    (hp : T + 1 + ∑ e, ((d e : ℕ) : ℤ) < (p : ℤ))
```

Abbreviated as Lean, with implicit arguments dropped. The statements of Theorems A, D, S, F and E are spelled out as Lean in the paper, in the preprint README and in the proof map, those of H and I in the paper and the README; the audit type-checks the printed statements of S, F and E verbatim and those of G, H and I with the namespaces `PartiteClique` and `CliqueNetwork` opened; the README's two blocks compile as printed.
* **Items, anchors, cuts.** `Cut.dstNode` maps an item's end to the anchor it enters or to a virtual node $K+1$. `Cut.Forward` requires `src e < dstNode e`. `Cut.exact_load_iff` (needs `0 < K`): load `T` on each of the $K$ cuts iff `outflow src d S 0 = T` and `outflow src d S t = inflow dst d S t` for every internal node `t`. The subsets counted by B are therefore the conserving selections of the record.
* **The oracle polynomial.** `ItemPolynomial.oraclePoly R src dst d D = padPoly R D * ∏ e, itemPoly R src dst d e`, where `itemPoly … e = capPoly R dst d e - X (src e) ^ d e` and `capPoly` is `1` or `X j ^ d e`. It is defined over any commutative ring; `ItemPolynomial.capOf dst x e` is the end of item `e` under a valuation `x` of the anchors, `ItemPolynomial.eval_oraclePoly` evaluates the polynomial at `x`, and `ItemPolynomial.oraclePoly_map` commutes with ring homomorphisms. The moment is taken over `ℚ`.
* **The ordered moment.** For `a : Fin K → ℕ` the monomial `∏ t, X t ^ a t` has moment `monoDen a = ∏ t, (t + 1 + prefixSum a t)⁻¹`, with `prefixSum a t = ∑ i ∈ Iic t, a i`. `orderedMoment` sums `coeff a * monoDen a` over the support. It is linear (`orderedMoment_add`, `_sum`, `_const_mul`). `iterIntegral K f y` is the iterated Bochner integral of `f` over $\{0<x_0<\cdots<x_{K-1}<y\}$, first coordinate innermost (`iterIntegral_zero`, `iterIntegral_succ`). `iterIntegral_eval` evaluates it on every real polynomial, `iterIntegral_eval_cast` identifies the real value of `orderedMoment f` with the integral of `f` mapped into `ℝ`, and `iterIntegral_one` gives the simplex volume `1/K!`.
* **The expansion.** `prod_sub_expand` expands a product of differences over the powerset in any commutative ring; `prod_pieces` identifies the `S`-term with the monomial of exponent `termExp S`, the sizes of the items of `S` at their start anchors and of the other items at their end anchors; `oraclePoly_expand` is the expansion of the oracle polynomial with the sign as a constant coefficient.
* **Prefix exponents.** `sum_indExp`: through anchor `t`, a forward item contributes its size once, at its end anchor if that is at most `t`, and once more if it is selected and crosses the cut behind `t`. `prefixSum_termExp`: the prefix of `termExp S` through `t` is `beta dst d t + cutLoad src dst d S (t+1)`. `cast_prefix_padded`: with `D` the padding of the record the prefix is `(t+1) * p + (cutLoad … - T)`, from `IntervalStarConstruction.prefix_pad` and `sum_Iic_eq_sum_range`.
* **The filter.** `IntervalPrimeFilter.Reduces p q z` is `∃ a b : ℤ, (b : ZMod p) ≠ 0 ∧ q = a / b ∧ z = a / b`. It is unique (`reducesUnique`), and closed under sums and products of integers and reducible rationals. `normalizedFilter`, `normalizedProduct`, `normalizedRange`, `normalizedWeightedRange` are the termwise filter. `SignedFilter.signedSum_reduces` applies it to the actual cut loads; every load error has magnitude below `p`.
* **The oracle size.** `exactOracleCard` needs `0 < K`, positive sizes and a nonnegative padding; `pad_nonneg_of_prime_bound` and `dummyLeaves_pad` provide the latter from `T + 1 + ∑ d < p`; `oracleCard_band` gives `K * p ≤ n < (K + 1) * p` from `T ≤ sinkMass < T + p`.
* **The order and the extensions.** `OracleResidue.oracleLe` is the reflexive-transitive closure of `IntervalStarHasse.Generator`; `oracleLe_partialOrder` proves it antisymmetric for forward items, using the strict rank increase along generators. `LinearExtensions X r` is `{f : X ≃ Fin (Fintype.card X) // ∀ a b, r a b → f a ≤ f b}` and `extensionCount` its cardinal.
* **The order polytope.** `OrderPolytope.orderPolytope X r` is the set of `x : X → ℝ` with `x v ∈ Icc 0 1` for every label and `x u ≤ x v` whenever `r u v`. It depends only on the reflexive-transitive closure (`orderPolytope_reflTransGen`), is closed (`isClosed_orderPolytope`) and compact (`isCompact_orderPolytope`), its indicator is integrable, and its volume is the integral of that indicator (`volume_orderPolytope`, through `FiberedIntegral.integral_indicator_one` and `volume_eq_ofReal_integral_indicator`).
* **The volume, by Fubini's theorem.** `OraclePolytope.oracleSplit` reads a valuation of the nodes by kind of node — anchors with roots, then private predecessors, then padding labels — and preserves Lebesgue measure (`measurePreserving_oracleSplit`, through `MeasurableEquiv.piCongrLeft`, `sumPiEquivProdPi`, `prodAssoc` and Mathlib's volume-preserving lemmas for them). `OraclePolytope.oracleRegion` is a fibered product of intervals: anchors in the ordered simplex, each root in `Icc (x (src e)) (capOf dst x e)`, each private predecessor in `Icc 0` and its root, each padding label in `Icc 0` and its anchor. `OraclePolytope.anchor_chain` puts the anchors in a chain in the oracle order, and `OraclePolytope.mem_orderPolytope_iff` says a valuation respects the oracle order exactly when its split lies in the oracle region; hence `oracleSplit` maps the order polytope onto it (`oracleSplit_image`), which makes the region measurable and of finite volume. `OraclePolytope.integral_indicator_oraclePolytope` then integrates out one class of coordinates after another: `FiberedIntegral.integral_prod_pi` (Fubini's theorem for an integrand that factors as `g y * ∏ i, f i y (w i)`), `FiberedIntegral.indicator_fibProd` (the indicator of a fibered product is the product of the indicators of its fibers), `OraclePolytope.integral_pad`, `integral_pred` and `integral_root` (the padding labels, the private predecessors and the roots, each over its interval: `FiberedIntegral.integral_indicator_Icc_one` and `integral_indicator_Icc_mul_pow`, the latter the root integral $(b^{m+1}-a^{m+1})/(m+1)$ of `OrderedStarVolume.one_star`), and `FiberedIntegral.integral_orderedSimplex` for the anchors: the Lebesgue integral of a continuous function over the closed ordered simplex is the iterated interval integral `iterIntegral`, by induction on the dimension through `MeasurableEquiv.piFinSuccAbove`. `OracleResidue.volume_oraclePolytope` and `volumeIdentity` are Theorem F; the integrability of the closed form is carried along at each level by `FiberedIntegral.integrable_prod_pi` and `Integrable.integral_prod_left`. The volume identity holds for every finite padding type `D i` and every finite predecessor type with `# (P e) + 1 = d e` (`OraclePolytope.afterRoot_eq`).
* **Stanley's identity.** For a labelling `f : X ≃ Fin (card X)` of a finite poset, `StanleyIdentity.chamber f` is the pullback of the ordered simplex `orderedSimplex (card X) 1` under `along f`, the change of coordinates `x ↦ x ∘ f.symm`; `measurePreserving_along` and `FiberedIntegral.volume_orderedSimplex` give `volume (chamber f) = 1 / (card X)!` (`volume_chamber`). `chamber_subset_orderPolytope`: the chamber of a labelling that respects the order lies in the order polytope. `exists_chamber_mem`: every point of the order polytope lies in such a chamber — the labels are ranked by the value of the point, ties broken by a labelling that respects the order, which exists by Szpilrajn's theorem (`extend_partialOrder`) and is read off `Fintype.orderIsoFinOfCardEq`; the rank map is a bijection because it is strictly monotone for a strict weak order (`hkey`, `hFinj`). So the order polytope is the union of the chambers (`orderPolytope_eq_iUnion_biUnion`). `chamber_inter_subset`: the chambers of two distinct labellings meet only where two coordinates coincide, since otherwise the composite labelling would be monotone and a monotone bijection of `Fin n` onto itself is the identity (`eq_id_of_monotone`); such a hyperplane is a proper subspace of the finite-dimensional space of valuations and has volume zero (`volume_hyperplane`, Mathlib's `addHaar_submodule`). `measure_biUnion_finset_of_pairwise_null` adds the volumes, and `volume_orderPolytope_eq` is Theorem S; `oracle_stanleyIdentity` is its instance for the oracle poset, whose order is a partial order for forward items.
* **The correction.** The first pass defined `VolumeIdentity` with `∑ e, d e` and stated Theorem E with $K!\,(\sum d)\,e(P)$. The root integral contributes $1/d_e$ per item, so the factor is $\prod e, d_e$: `OracleResidue.sizeProduct` is the product, `volumeIdentity` proves `V * ∏ d = oracleMoment` for `V = oracleVolume`, and the unit of Theorem E is `K! * ∏ e, d e`, nonzero modulo `p` because `K < p` and every `d e` lies in `0 < d e < p` (a prime dividing a product divides a factor).
* **The network (third pass).** `PartiteClique.PartiteGraph k` has color classes `V i`, a positive code on each, injective on its class and at most `N`, and an edge set between any two classes; `IsMClique G v` picks one vertex of every class with every pair an edge; `mcliques` and `mcliqueCount` count them, and `Pair k` has $k$ choose 2 elements. `CliqueNetwork.Shape k G` names the `m` injectors by an enumeration `ord : Fin m ≃ Pair k` of the color pairs, the carry range `[0, U]` and `2 ≤ k`. An `Item` is `source`, `edge a xy`, `carry a q`, `left a x`, `right a y` or `sel i x`; `src` and `dst` number the nodes as in the record, so every item points forward (`forward`). `tag`, `payload` and `d = W * tag + payload` are those of the record. `Network` adds `B`, `C`, `H`, `W` and the inequalities `k * N ^ 2 < B`, `k * Amax < C`, `m * (1 + C) * Amax ≤ U`, `2 * m + 2 < H`, `2 * (∑ a, # (Edge a)) + 2 < H` and `∑ payload < W`, with `Amax = B * N + N ^ 2`. `Conserves net S` is load `T` on every one of the `1 + 2m + k` cuts, which `Cut.exact_load_iff` turns into supply `T` at the source and conservation of size at every internal node (`conserve_out_zero`, `conserve_node`). The size leaving or entering a node through the items of `S` is a sum over the item families (`sum_leave_inj`, `sum_enter_pair`, `sum_leave_col`, …, `outflow_eq`, `inflow_eq`).
* **The bijection (Theorem G).** `injector_nf`: at every injector the tag balance with `H > 2m + 2` forces one real edge and one carry, and the carry out of injector `a` is `U` minus the payloads of the edges chosen at the injectors up to `a` (`SerialFlowConservation.injector_normal_form`, `residual_exists_unique`, with `U_lt_W` and `payload_family_lt`). `pair_nf`: the pair node passes its edge on to exactly its two endpoints, since `split_d` separates tag and payload and `C > 2 * Amax` (`pair_role_one_of_pointwise`). `color_nf`: the color node of `i` selects one vertex, and every endpoint the node receives has its code, so it is the common vertex of those endpoints, codes being injective on a class (`color_selector_one`, `color_roles_extract`). `conserves_eq_subsetOf`: the selected vertices form a multicolored clique and `S` is their `subsetOf`. `subsetOf_conserves` and `subsetOf_injective`: the subset of a clique conserves, and two cliques give two subsets. So `conserves_iff`, and `card_conserves`: every conserving subset has `4m + k + 1` items.
* **The signed count (Theorem H).** `signedCount_eq`: the signed sum is `Finset.sum_nbij` of the sum over the multicolored cliques, of sign `(-1) ^ (4m + k + 1)`, so it is that sign times `mcliqueCount G`. The record's $k!$ times the number of $k$-cliques is this count for a $k$-partite graph whose multicolored cliques are the $k$-cliques with their vertices ordered by color; that passage is written.
* **The residue for a network (Theorem I).** `d_pos` (tags positive, payloads nonnegative), `forward`, `T_le_sinkMass` (the carries out of the last injector end at the cap and weigh `(U + 1) * W * H + U(U + 1)/2`, at least `W(H + 2m) + U` when `1 ≤ U`, using `U < W` and `2m + 2 < H`) and `sinkMass_lt` (the sink mass is at most the total size) discharge the hypotheses of `StanleyIdentity.oracleResidue_zmod` and `oracleResidue` for every network; `extensionCount_residue_zmod` and `extensionCount_residue` rewrite their signed count by Theorem H.
* **The smallest fixture.** The audit evaluates, for one anchor, one unit item to the cap, `T = 1`, `p = 5`: `signedSum = 1/20`, `signedCount = -1`, five labels, the moment identity, `normalizedMoment_reduces` at `n! = 120 = 5 * 24`, `fixture_volume` (the order polytope of the fixture has volume $1/20$) and `fixture_extensionCount` ($3! = 6$, derived from Theorem S and that volume, not by enumeration).
* **The smallest network.** Two colors with one vertex each, of code 1, joined by one edge: `fxG`. The smallest network of the record for it has `m = 1`, `B = 3`, `C = 9`, `U = 40`, `H = 5`, `W = 1000` and 47 items; the audit decides every inequality of the record (`fxNet`), proves that the one tuple is the one multicolored clique (`fixture_mcliqueCount`), that the clique's subset has seven items, and that the signed count is `-1` from Theorem H, not by enumerating $2^{47}$ subsets (`fixture_network_signedCount`); it decides `T + 1 + ∑ d = 226021` (`fixture_network_sizes`) and instantiates Theorem I for `p = 1000003`, a prime by `norm_num`.

## What remains written, not checked
These are the exact gaps between the record and a single Lean theorem "counting linear extensions is #W[1]-hard for the star-modulus parameter".

1. **The parameterized complexity**: the FPT time of the construction (the item sizes $f(k)\,\mathrm{poly}(N)$ and the number of items), the prime search, the Chinese remainder reconstruction and the resulting hardness by Hasse feedback vertex number, treedepth and treewidth.
2. **The passage from $k$-cliques to multicolored cliques**: Theorem H counts the multicolored cliques of a $k$-partite graph; the record's $k!$ times the number of $k$-cliques is the standard coloring step, written.
3. **The completeness of the promised interval-star normal form** and **the #W[P] upper bound** with a supplied Hasse feedback set: both read, with their local pieces in Lean (`IntervalFactorClique.weighted_count`, `FiniteFieldQuadrature`), not assembled.

The combinatorial half of the first pass's list is closed in the third pass, for the network as `CliqueNetwork.Network` defines it; the two analytic gaps were closed in the second pass: the Fubini evaluation of the volume of the constructed polytope as the ordered moment of the oracle polynomial over $\prod d$ (`OracleResidue.volumeIdentity`) and Stanley's identity (`StanleyIdentity.volume_orderPolytope_eq`, `oracle_stanleyIdentity`). No theorem of the paper is conditional. The record was read end to end against the Lean that exists in the first pass; no error was found in it on paper. Checked by hand in that pass: the tag balance at the injectors (`H > 2`·cap forces one carry and one edge), the radix separations at the pair nodes ($2\,\mathrm{Amax}<C$) and the color nodes ($(k-1)\,\mathrm{Amax}<C$, with $C>k\,\mathrm{Amax}$), the variance identity forcing equal endpoint codes, the bound $S\ge 2WH>T$ from the two carries of payloads 0 and 1, the treedepth $K+2$ and height $2K+2$ of the query posets, and the bound $N^k$ on the multicolored clique count. The third pass checks in Lean the first five of these for the network as defined (`injector_nf`, `pair_nf`, `color_nf`, `T_le_sinkMass`; the equal endpoint codes through the record's local lemmas, which rest on `SelectableFlowMoments.encoded_moments_constant`, and the sink bound `T ≤ sinkMass` through all `U + 1` carries of the last injector, which include those of payloads 0 and 1); the treedepth and height of the query posets and the bound $N^k$ on the clique count remain hand-checked. The membership and upper-bound notes were read, not checked line by line.

## The record against the literature

The record's README and the PR body describe Eiben, Ganian, Kangas and Ordyniak (ESA 2016) as having "given decision W[1]-hardness by Hasse treewidth" and "explicitly left the counting-level strengthening open". Read directly, their paper is titled *Counting Linear Extensions: Parameterizations by Treewidth*; its Theorem 7 reads "#LE parameterized by the treewidth of the cover graph of the input poset does not admit an fpt algorithm unless W[1] = FPT", proved by an FPT Turing reduction from the **decision** problem Equitable Coloring[tw] with primes between $n$ and $n^2$ and a divisibility filter. They write: "because Equitable Coloring[tw] is not known to be #W[1]-hard, this does not immediately imply #W[1]-hardness for counting the number of linear extensions", and conclude: "it would also be interesting to establish whether our hardness result for #LE can be sharpened to #W[1]-hardness and to obtain matching membership results", asking in the same paragraph about "stronger parameterizations … the treedepth or even vertex cover number of the poset- or cover graph". So the counting level was settled as fixed-parameter intractability; what was left open is the #W[1]-hardness of counting and the larger parameters. The record's reduction, from the #W[1]-complete clique counting problem, is addressed to those two questions. The paper and the proof map state the corrected relation. The record's files are kept unchanged as provenance; its wording stands as received.

## Provenance and integration
Incoming draft [#194](https://github.com/derekblair/math-proofs/pull/194) at `76a8747f8d3eed2c844e0302d0791e638edc1cfb` supplied the 18-file [research record](research/reports/2026-11-29-hasse-star-forest-hardness/): the README, two further notes, nine Lean files, five Python replays and a check script. The record states that the full reduction "is written mathematics, not a single Lean theorem", makes no priority claim, and reports that the direct Google endpoint was inaccessible to it.

Merge `70e42d15f86f5bb1674c570fddc385402138a66b` has parents `76a8747f8d` and master `5833581e9cd6ad9c9cbfa30f918baccce80f3e07` (through #193). The record has tree `c46238930f191834f7f5921dd14b2d69b7c71ec6`, at that merge, at the head of the first pass, at the head of the second pass and at the head of this pass; the record's files are unchanged.

The first pass's verified Lean snapshot is `d4dbd5c891fd91d18225095575bc6224b55d3026` and its head `549a3f15e5b8dcae170ec3e634c8a7d899ede52d`: fourteen modules, with Theorem E conditional on two order-polytope identities. The second pass added `FiberedIntegral`, `OrderPolytope` and `OraclePolytope` (Theorem F), corrected the size factor and reduced Theorem E to Stanley's identity alone; its verified Lean snapshot is `a6c1fe20479d15864c9778d2229cf19980da735c`, seventeen modules, built and replayed on 19 December 2026 from 06:51:38 to 07:20:28 PST (17 modules in 369 s, `leanchecker` in 22 min 25 s), in the session scratch under `final2/`. Merge `0aec1266c3` of master `0129199622de0fe1223425348c5cbc4f51086f3b` (through #191) has parents `a6c1fe2047` and that master; its one conflict, in `lean/Mathproofs.lean`, where both sides append to the import list, was resolved as the union, this PR's block and then master's `import MathProofs.HasseTreedepth`. This pass adds `StanleyIdentity` (Theorems S and E) and extends `FiberedIntegral` (the volume of the ordered simplex and of a set of finite volume); its verified Lean snapshot is `3f01a718955533a2440d5122327d61919d383e08`, eighteen modules. (The intermediate commit `cc2eafe166` is a checkpoint of an unfinished draft of `OrderPolytope.lean` from the second pass; the verified content of every module is that of `3f01a71895`.) The third pass (20 December 2026) adds `PartiteClique`, `CliqueNetwork`, `CliqueNetworkBijection` and `CliqueNetworkResidue` and extends the audit; its verified Lean snapshot is `1d9406a414c20426dda1706f1153372b3ef9b20d`, twenty-two modules, built and replayed on 20 December 2026 (below). On top of that snapshot the branch carries only commits that add the four umbrella imports in `lean/Mathproofs.lean` and record the paper, the README, the proof map, `CONTENTS.md` and this file; they touch no other Lean source, and the twenty-two module sources and the audit at the head are those of the snapshot.

The merge's tree differs from master's tree `2c63465f216cffa4cf6bf0e5ecc844effe025d4f` by exactly the files of this PR: the 18 record files, the 22 modules, the audit, the Hasse star forest block of `lean/Mathproofs.lean`, the proof map, the preprint directory, this file and its entry in `CONTENTS.md`. On top of the merge and the third pass's Lean snapshot the branch carries only the commits named above. The `lakefile.lean` needs no change: its `MathProofs` glob covers the new directory. All master entries and imports remain in place.

### The record's replays

The record's `check.sh` compiles its nine Lean files standalone and runs its five Python replays. Replayed from the archive of the first pass's verified commit `d4dbd5c891` on 17 December 2026; the record has the same tree at this head and was not replayed again. The five Python replays are pure computation with no network access and no file access beyond their siblings; under Python 3.12.3 each exited 0 with its recorded output: `serial-flow-replay` all 4,096 two-vertex-per-color tripartite graphs, clique-count histogram 0: 1 699, 1: 1 296, 2: 696, 3: 264, 4: 104, 5: 24, 6: 12, 8: 1; `interval-star-filter-replay` 120 exact grouped counts, 60 literal labelled counts, 64 positive and 35 negative signed coefficients; `independent-cut-replay` seven target and prime fixtures; `interval-factor-membership-replay` 96 labelled-ideal-to-factor comparisons; `hasse-forest-quadrature-replay` 100 exact modular quadratures, 44 with multiple anchors. The `check.sh` also compiles the nine Lean files standalone with `--root` set to the record; that compile ran from 21:13 to 22:10 PST on 17 December, every compiler start waiting for the shared lock: exit 0 for all nine files with 2.5–4.4 s of compile time each and 6.47 GiB at most, the 36 `#print axioms` lines naming only the three standard axioms or a subset of them, and the word scan empty. The same nine files, modulo import lines and the removed `#print axioms` lines, are the nine mirrored modules of the fresh build below. None of these replays supplies a premise.

## Fresh build, audit and replay
Verified on nibbles, 20 December 2026 PST, from the verified Lean snapshot `1d9406a414`. The whole run took the exclusive `flock` on `/tmp/math-lean-build.lock` once — for an audit pre-check against the lane's development objects, the fresh build, the audit and the kernel replay — and waited 0 s for it; during the development of this pass single dev compiles waited up to 27 minutes for the same lock, held by other lanes. Each compiler start also required at least 5 GiB of available memory and the 100 GiB disk floor; the memory and disk gates never delayed a start. The build, audit and replay passed from 11:54:37 to 12:15:45 PST, the lock held once for 1,342 s from 11:53:23 PST, after a pre-check of the audit that passed in 3 s. The smallest free-space sample was 151269326848 bytes, of 151305392128 at the start. The lane's systemd scope limits memory to 4 GiB: no out-of-memory event occurred, and the largest peak resident size of a process as reported by `/usr/bin/time` was 5.91 GiB, mostly shared read-only Mathlib pages. Build outputs went to session scratch under the project workshop (`verify194b.scratch/final/`), since this lane cannot write to `/tmp`. No fetched scripts or hooks ran, and no fetched Lean source was compiled. Local verification was independent of GitHub Actions.

1. Used elan Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The dependency libraries came read-only from an existing project checkout on this machine. All nine dependency checkouts matched `lean/lake-manifest.json` revision for revision with clean tracked files. Only their library directories were on the search path. The SHA-256 list of all 9,049 dependency `.olean` files was identical before and after the run, with digest `5ee8ada5ce03c010a5a3df1e98cd3ad61f0bed5d1634413713ea0fcf7878acb4`.
2. `git archive` of `1d9406a414` went into an empty directory. The 22 local sources reachable from `MathProofs.HasseStarForest.CliqueNetworkResidue`, the audit and the three pin files were copied from it into a second empty directory, and each of the 26 files was compared by git blob identifier with the verified commit, with no mismatch. Compiled from an empty output tree in import order, prepending only that tree to the search path. Each invocation used `lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . -o OUT/MODULE.olean -i OUT/MODULE.ilean MODULE.lean`. The 22 compiles took 66 s of wall time, 2.5–4.5 s each. All 22 module logs were empty.
3. Ran `lean --trust=0 -s 65536 -DwarningAsError=true HasseStarForestAudit.lean`. Exit 0 in 3.1 s. All **110** explicit `#print axioms` queries are standard: 107 exactly `[propext, Classical.choice, Quot.sound]`, and three a subset of it — `OraclePolytope.anchor_chain` `[propext, Quot.sound]`, `ItemPolynomial.capOf_of_some` `[propext]` and `IntervalStarConstruction.pad_nonneg` `[propext, Quot.sound]`. The audit also ran `collectAxioms` on every project declaration, private ones included, and rejected dependencies outside the standard list.
4. Ran `leanchecker --fresh -v MathProofs.HasseStarForest.CliqueNetworkResidue` on the new objects. This replays every constant of the entry module and its whole import closure into an empty kernel environment. Exit 0 after 19 min 52.6 s with peak resident memory 8.25 GiB.
5. As a negative control, `leanchecker MathProofs.HasseStarForest.CliqueNetworkResidue.Missing` exited 1.

| Project modules in the import graph | Modules | Declarations | Theorems |
|---|---:|---:|---:|
| `IntervalStarHasse` | 1 | 87 | 41 |
| `IntervalStarConstruction` | 1 | 16 | 13 |
| `IntervalPrimeFilter` | 1 | 19 | 17 |
| `IntervalStarOracleSize` | 1 | 38 | 27 |
| `OrderedStarVolume` | 1 | 25 | 15 |
| `SelectableFlowMoments` | 1 | 4 | 4 |
| `SerialFlowConservation` | 1 | 39 | 39 |
| `IntervalFactorClique` | 1 | 22 | 15 |
| `FiniteFieldQuadrature` | 1 | 17 | 14 |
| `OrderedIntegral` | 1 | 37 | 29 |
| `Cut` | 1 | 40 | 34 |
| `SignedFilter` | 1 | 12 | 9 |
| `FiberedIntegral` | 1 | 30 | 28 |
| `OrderPolytope` | 1 | 13 | 12 |
| `ItemPolynomial` | 1 | 44 | 36 |
| `OraclePolytope` | 1 | 41 | 26 |
| `OracleResidue` | 1 | 28 | 18 |
| `StanleyIdentity` | 1 | 33 | 29 |
| `PartiteClique` | 1 | 35 | 10 |
| `CliqueNetwork` | 1 | 406 | 296 |
| `CliqueNetworkBijection` | 1 | 200 | 178 |
| `CliqueNetworkResidue` | 1 | 27 | 27 |
| **Total** | **22** | **1213** | **917** |

```text
modules=22 declarations=1213 theorems=917 axioms=#[propext, Classical.choice, Quot.sound]
```

A word scan of the 22 sources and the audit found zero `sorry`, `admit`, `native_decide` or `unsafe`, and no `axiom` declaration. The word occurs in the audit only in `#print axioms` lines and the error-message strings of the sweep. `git diff --check` reports nothing, from master to the branch head.

## Paper
[Reproduction instructions](preprints/hasse-star-forest-linear-extensions/README.md) give the build. The machine has no TeX Live; the paper was built with the installed Tectonic 0.17.0 in untrusted mode from a local copy of its file bundle, with shell escape unavailable and no network. As a control of the setup, the same procedure rebuilt the committed six-page paper of the first pass, `899148ce…`, byte for byte from its TeX source (first pass). Two fresh builds of this paper with `SOURCE_DATE_EPOCH=1797552000` produced identical eight-page PDFs, and a run of the README procedure from the committed directory reproduced the committed file again (third pass). The TeX log records no errors, no warnings and no overfull or underfull boxes. All 18 fonts are embedded Type 1C subsets. Poppler parsed and rendered every page and all eight were inspected; Ghostscript accepted the file. The diagram is unchanged. The second pass added Theorem F and restated Theorem E under Stanley's identity with the factor $\prod d$ (`2800e482…`, superseded); the third pass's version of 19 December 2026 added Theorem S and its paragraph, stated Theorem E without hypotheses and updated the module map to eighteen modules and 545 declarations (`aef10a17…`, superseded); this version adds Section 3 with Theorems G, H and I and the smallest network, restates the abstract, the entry modules, the module map (twenty-two modules, 1213 declarations, 917 theorems, 110 axiom prints), the scope and the literature note accordingly, and is dated 20 December 2026. The paper grew from six to eight pages; the leading is unchanged.

| Artifact | SHA-256 |
|---|---|
| [paper.tex](preprints/hasse-star-forest-linear-extensions/paper.tex) | `2dc01bde115e7c2f070d165b170ad5e189e964b6d7e0e50524fc5b419523e8cb` |
| [paper.pdf](preprints/hasse-star-forest-linear-extensions/paper.pdf) | `d4e9230743551f4871af4dec1d6ac184ad8103a6e137f8c09090c1245607f5fa` |

## Novelty and prior work

Google was queried first through a live browser, headless Chrome, on 17 December 2026 PST: thirty queries between 15:20 and 15:56 and one repeat at 20:51, combining "counting linear extensions" with "#W[1]-hard", "#W[1]-complete", "#W[1]-hardness", "W[1]-hard", "feedback vertex set", "vertex cover", "modulator", "star forest", "interval", "sparse posets", "restricted posets", with "linear extensions" and "treedepth", "multicolored clique", "order polytope" and "#W[1]", "#LE" with "#W[P]", the names of Eiben, Ganian, Kangas and Ordyniak, the phrase "sharpened to #W[1]-hardness", and the record's own phrases "Hasse star forest" and "near Hasse star forests". The first ten were sent with their first word cut off by a script fault and are recorded as such; the remaining twenty were sent as written. Three requests, at 15:30 and 15:33, were answered by the automated-traffic check and each succeeded when repeated later. Every successful request returned a results page. The screenshots, page text and extracted links are in the session scratch, with an index.

The quoted search for "counting linear extensions" with "#W[1]-hard" returned one result, a Stack Exchange question of 19 October 2016 listing counting linear extensions among problems whose decision version is easy; one of its five answers cites the classical #P-completeness, and none mentions parameterized complexity. The searches with "feedback vertex set", "treedepth", "vertex cover", "modulator", "star forest", "multicolored clique" and "order polytope" returned the anchor paper, restricted-poset #P-completeness, algorithms, and unrelated uses of the words; Google relaxed the quotes where nothing matched. No result states a #W[1]-hardness of counting linear extensions, or a hardness by the Hasse feedback vertex number, treedepth or vertex cover number.

The primary sources were then read directly.

* Eiben, Ganian, Kangas and Ordyniak, [ESA 2016](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2016.39), LIPIcs 57, 39:1–39:18, doi:10.4230/LIPIcs.ESA.2016.39, read from the Dagstuhl PDF (18 pages, SHA-256 `4686ffe62527316cba430154b5519c0820230a3fbfe72cc6315baf102c7cea61`): abstract, Section 1.1, Theorem 7, the proof outline, the concluding summary of the reduction and Section 5, quoted above. The journal record, *Algorithmica* 81 (2019) 1657–1683, doi:10.1007/s00453-018-0496-4, was confirmed in Crossref.
* Kangas, Hankala, Niinimäki and Koivisto, [Counting Linear Extensions of Sparse Posets](https://www.ijcai.org/proceedings/2016/0092.pdf), IJCAI 2016, pp. 603–609 (SHA-256 `bd32d7cee94ea4cf85d09d17674537a7631c75fcf181022d5a35a1139b0d05b9`): an $O(n^{t+4})$ algorithm by cover-graph treewidth; their conclusion asks "Does such an algorithm exist for the treewidth of the cover graph or some other poset parameter?"
* Chan and Pak, [Linear extensions of finite posets](https://arxiv.org/abs/2311.02743), arXiv:2311.02743v2, 26 February 2025; EMS Surveys in the Mathematical Sciences (2025), doi:10.4171/emss/97 (SHA-256 of the arXiv PDF `8bc8c4a0f4c5bc54d579e95aff3e38e1bb97e904ce16c9d91dec451d897c2f87`): §2.4 states $V(O_P)=e(P)/n!$ from Stanley; Theorem 12.1 lists "#LE is in FP for … posets with bounded treewidth [EGKO16]"; the survey records no parameterized hardness beyond [4].
* Stanley, [Two Poset Polytopes](https://math.mit.edu/~rstan/pubs/pubfiles/66.pdf), Discrete Comput. Geom. 1 (1986) 9–23 (SHA-256 `5e5bc631f9f36377f80c6f39d3ff19660f3d21ed16aff655960141fde9a61f28`): Theorem 4.1 and Corollary 4.2, $V(O(P))=e(P)/n!$, the identity left as a hypothesis of Theorem E.
* Dittmer and Pak, Counting linear extensions of restricted posets, Electron. J. Combin. (2020), doi:10.37236/8552, arXiv:1802.06312: #P-completeness for posets of height two, of dimension two and incidence posets, from the arXiv abstract.
* The Stack Exchange question 36794 and its five answers were read through the Stack Exchange API; the page itself refused the request.

The arXiv record was swept the same day: "counting linear extensions" returns 19 papers, with "parameterized" none, and "linear extensions" with "#W[1]" or "W[1]" returns five, three on queue layouts of posets and two on function spaces; by title and abstract none treats a parameterized hardness of counting. OpenAlex returns 34 works titled on counting linear extensions; the only parameterized hardness among them is [4]; 46 works match "linear extensions" with "#W[1]-hard", none on counting; and of the 17 works citing the journal version of [4], by title none is a parameterized hardness result for #LE. Semantic Scholar refused the request (HTTP 429) and was not used.

No priority is claimed. The reduction has not been refereed; the formalization certifies its analytic step and its combinatorial half, not the reduction's complexity bounds. No new search was run on 18–20 December 2026: the later tranches add no claim beyond the Fubini evaluation of a polytope's volume, Stanley's identity, both classical, and the bijection and the counting identity already in the record; they add no priority wording.

## Scope
Theorems A–D, F, S and E hold for every finite item set with forward items and positive sizes, with the padding of the record; they do not depend on the network of the reduction, and none is conditional. Theorems G, H and I hold for every `CliqueNetwork.Network`: every $k$-partite graph with $k \ge 2$ and radices meeting the inequalities of the record. They do not bound the sizes or the number of the items in terms of $k$ and $N$; that the construction is FPT is written. The hardness, completeness and upper-bound statements of the record are written. The record's replays are exact computation in Python, `[COMPUTED]`, not certified by the kernel, and are not used by any Lean proof. The treedepth, height and size bounds of the query posets are written. Nothing here bears on the interval orders of Theorem 12.1's remark or on approximate counting.

## Reproduction
From the verified commit, in a fresh directory holding the twenty-two sources, the audit and the pin files, with `OUT` empty and `DEPS` the colon-separated library directories of the pinned dependencies:

```bash
TC=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0
export PATH="$TC/bin:$PATH"
while read -r m; do
  test "$(df --output=avail -B1 . | tail -1)" -gt 107374182400
  flock /tmp/math-lean-build.lock \
    env LEAN_PATH="$OUT:$DEPS" lean -j2 --trust=0 -s 65536 -DwarningAsError=true -R . \
    -o "$OUT/${m//.//}.olean" -i "$OUT/${m//.//}.ilean" "${m//.//}.lean" < /dev/null
done < modules.txt   # the twenty-two dotted module names in import order
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$OUT:$DEPS" lean --trust=0 -s 65536 -DwarningAsError=true HasseStarForestAudit.lean
flock /tmp/math-lean-build.lock \
  env LEAN_PATH="$TC/lib/lean:$OUT:$DEPS" leanchecker --fresh -v MathProofs.HasseStarForest.CliqueNetworkResidue
```

`modules.txt` is:

```text
MathProofs.HasseStarForest.IntervalStarHasse
MathProofs.HasseStarForest.IntervalStarConstruction
MathProofs.HasseStarForest.IntervalPrimeFilter
MathProofs.HasseStarForest.SelectableFlowMoments
MathProofs.HasseStarForest.OrderedStarVolume
MathProofs.HasseStarForest.SerialFlowConservation
MathProofs.HasseStarForest.IntervalStarOracleSize
MathProofs.HasseStarForest.IntervalFactorClique
MathProofs.HasseStarForest.FiniteFieldQuadrature
MathProofs.HasseStarForest.OrderedIntegral
MathProofs.HasseStarForest.Cut
MathProofs.HasseStarForest.SignedFilter
MathProofs.HasseStarForest.FiberedIntegral
MathProofs.HasseStarForest.OrderPolytope
MathProofs.HasseStarForest.ItemPolynomial
MathProofs.HasseStarForest.OraclePolytope
MathProofs.HasseStarForest.OracleResidue
MathProofs.HasseStarForest.StanleyIdentity
MathProofs.HasseStarForest.PartiteClique
MathProofs.HasseStarForest.CliqueNetwork
MathProofs.HasseStarForest.CliqueNetworkBijection
MathProofs.HasseStarForest.CliqueNetworkResidue
```

The record's own checks are `bash research/reports/2026-11-29-hasse-star-forest-hardness/check.sh` from the repository root.
