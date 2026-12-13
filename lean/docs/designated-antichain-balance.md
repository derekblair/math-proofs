# Strict balance inside designated antichains

[Paper](../../preprints/designated-antichain-balance/paper.pdf) · [Source](../../preprints/designated-antichain-balance/paper.tex) · [Verification](../../VERIFY-146.md) · [Original dossier](../../research/reports/2026-11-29-designated-antichain-balance/)

Choose a linear extension uniformly from a finite partial order on `n` elements. Fix an antichain `T` of `t` labels. The pair we seek must lie **inside** `T`. An outsider below at least one label is a lower distinguisher. An outsider above at least one label is an upper distinguisher. Its omission set consists of the labels incomparable with it. Neutral outsiders are incomparable with every label.

The headline result is `four_cap_one_balance`. If `t ≥ 4` and every distinguisher omits at most one label, there are distinct `x,y ∈ T` with

$$
\min\{\Pr[x\prec y],\Pr[y\prec x]\}\ \ge\ \frac13+\frac{10}{3(n+4)^2}.
$$

Neutral outsiders can have arbitrary relations consistent with the partial order. The threshold four is sharp. In `witness_n7_k0` the seven-element order has 18 extensions and three designated labels, with no pair in that triple strictly balanced.

## Import and entry points

```lean
import MathProofs.DesignatedAntichainBalance

open DesignatedAntichainBalance

#check four_cap_one_balance
#check four_disjoint_omissions_balance
#check headline_balance_thresholds
#check headline_unilateral_pin_bounds
#check unilateral_pin_sharp_limit_one_ninth
```

The [umbrella](../MathProofs/DesignatedAntichainBalance.lean) is imported by [Mathproofs.lean](../Mathproofs.lean). The family uses `PosetSharedMiddle.LinExt` and `PosetSharedMiddle.prob`. The two bundles in [Main](../MathProofs/DesignatedAntichainBalance/Main.lean) collect four strict-balance thresholds and five finite pin estimates. The individual theorems expose their precise margins and hypotheses.

## Thresholds for finite orders

`HasSideCaps T ℓ r` bounds each lower omission by `ℓ` and each upper omission by `r`. `HasBalanceMargin T m` means both orientation probabilities for some pair are at least `m`. `HasStrictBalance T` requires both to exceed `1/3`. In the table, `d(n)` denotes

$$
d(n)=\frac{1}{18\binom n4\binom{n-4}{\lfloor(n-4)/2\rfloor}}.
$$

| Sufficient hypothesis | Minimum number of labels required by the theorem | Guaranteed excess over 1/3 | Lean theorem |
|---|---:|---|---|
| Caps (1,1) | 4 | `10 / (3(n+4)²)` | `four_cap_one_balance` |
| Distinct omission sets disjoint on each side, with no cap | 4 | `d(n)` | `four_disjoint_omissions_balance` |
| Caps (2,2) with `q` conflicts | `q+4` | `d(n)` | `type_conflict_balance` |
| Caps (2,2) with at most four distinct nonempty types pooled across both sides | 6 | `d(n)` | `six_four_types_balance` |
| Caps (2,1) or (1,2) | 7 | `1 / (6n³)` | `cap_two_one_seven_balance`, `cap_one_two_seven_balance` |
| Caps (2,2) | 10 | `1 / (6n⁴)` | `cap_two_two_ten_balance` |
| Caps (k,0) or (0,k), `k ≥ 1` | `2k+1` | `1 / (6n^k)` | `cap_one_sided_lower_balance`, `cap_one_sided_upper_balance` |
| General caps (ℓ,r) | `max(2, 3(ℓ+r)+1)` | `1 / (6n^(ℓ+r))` | `sparse_perimeter_balance` |

A **conflict** is an unordered pair of distinct intersecting omission sets on one side. Count the two sides separately and ignore repetitions of a type on a side. One conflict can flag two edges of the graph on labels. The graph-edge count appears in `conflict_count_balance`. The side-by-side type count appears in `typeConflictCount`. Picking one common label from each conflict covers the flagged graph. For budgets 0, 1 and 2 the thresholds 4, 5 and 6 are exact by `type_conflict_sharp`, using the orders of sizes 7, 11 and 15.

## Proof map

The [source directory](../MathProofs/DesignatedAntichainBalance/) contains 20 modules, including `Main`.

| Modules | Role |
|---|---|
| `Basic`, `Perimeter` | Reduce failure of a margin to a canonical majority order. Cancel middle comparisons by swaps. Bound the baseline probability and score sorted perimeter patterns. |
| `RelaxedFront` | Prove the optimum minimum forward bias `k/(3k−2)` on `2k` labels for mixtures of sorted size-`k` fronts. The construction survives positive uniform dilution. |
| `EndpointTilt` | Obtain strict balance among internal twins under positive endpoint weights. The thresholds are `3(p+q)+1` for `p+q ≥ 1`, three for one first slot and five for first and last slots. `Perimeter` evaluates the four-label counterexample on every permutation. |
| `Witnesses` | Construct actual obstructions on `p+r+1` labels for `p+r ≥ 1`. Certify order-ideal recurrences, extension totals and failure of strict balance on orders of sizes 7, 11, 14, 15, 16, 17 and 21. |
| `MarkedGapPolytope`, `MarkedGap` | Prove order-polytope volume and slot identities, log-concavity, positive association and moment inequalities. These connect the finite certificates to the extension measure. |
| `FourCapOne`, `OmissionRamsey` | Bound endpoint competition and rotation costs. Transfer the margin through an independent four-set in the omission graph, including triangle-free graphs on at least nine labels and bipartite graphs on at least seven. |
| `FourDisjointCert`, `FourDisjoint` | Verify profile bounds and apply them to actual extension counts, then transfer through independent sets and vertex covers in the flagged graph. |
| `FourTypes`, `TypeConflicts` | Cover all active types with two labels for the four-type criterion. Count actual type pairs and certify the first three sharp conflict budgets. |
| `MarkedNine` | Derive necessary second-slot and heavy-first inequalities. Exclude two specified mixed nine-label laws, `M9` and `S9`. |
| `RegularHammock` | Count openings and prove a swap-ratio bound for regular hammocks. Guarantee both orientations at least `51/151` for five or more labels and `9/25` for six or more. Exclude a specified six-label product law. |
| `UnilateralPinCert`, `UnilateralPin` | Relate the 31-variable moment constraints to triples and verify the 79-leaf certificate for `M ≤ 21`. Prove the deficit, pair-free and large-`M` estimates. |
| `SplitSix`, `UnilateralPinLimit` | Prove the cross-bias identity, six sufficient regimes, the private-cohort bound and the sharp limiting pin value. |

## Pins and split triples

For a unilateral triple with caps (2,0), order its labels so that every forward comparison has probability at least `2/3`. Write `β` for the probability of no excursion, `M = 6/β`, and `p` for the probability that the last label of this order precedes some lower distinguisher. The following bounds have no restrictions on neutral relations.

| Hypothesis | Bound on `p` |
|---|---|
| All such triples | `p < 1/3 − 29β/120` and `p ≤ 1/9 + 13,447,298β` |
| `M ≤ 21` | `p ≤ 9/44` |
| `M ≥ 2500` | `p < 5/24` |
| `M ≥ 2²⁴` | `p < 1/6` |
| `M ≥ 2⁶⁴`, `η = M^(−1/8)` | `p ≤ max(2/M + 24η, 1/9 + 32η²) < 1/6` |

The two-star family has `p = b/(3(3b+4))` and `β ≤ 2/(b+2)`. This proves optimality of the limiting `1/9` as `β → 0`. The limit theorem makes no uniform finite `1/9` claim.

For `IsSplitSix A B` the lower omissions lie in `A` and upper omissions in `B`. Each block has three labels. The signed cross bias equals the probability of the union of the corresponding pin events. The union bound gives strict balance when both sides have at most one pair type, when one side has an unomitted label, or when both have `M ≥ 2²⁴`. Three further cases pair a side with at most one pair type with an opposite side satisfying `M ≤ 21`, `M ≥ 2500`, or the private-cohort common-gate hypothesis. The latter gives `p ≤ 8/45` under that extra geometry.

The stronger conclusion in `split_six_pair_free_cross` applies when both sides have at most one pair type and neither triple has a strict internal pair. Both orientations of a cross pair then exceed `3/8`. In `split_six_small_pin_balance_left` a single lower pin at most `29β_B/120` guarantees strict balance with no restriction on the number of pair types. The right-hand version is dual.

## Scope

The sharp thresholds ten and `2k+1` concern the exchangeable-middle relaxation. In actual posets the unrestricted cap-(2,2) threshold remains between six and ten. The proofs leave open the general split-six case, the exact threshold for conflict budget three and the unrestricted 1/3–2/3 conjecture. No blanket mixed-case estimate fills `21 < M < 2500`. The [receipt](../../VERIFY-146.md) distinguishes proved results from unverified computational claims and other statements outside the formalization.
