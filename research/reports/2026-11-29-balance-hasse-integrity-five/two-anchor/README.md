# Two named anchors, residual Hasse components of order at most three

**Theorem (finite computer-assisted verification).** Every nonchain finite poset whose Hasse graph has a two-vertex deletion set leaving components of order at most three has an incomparable pair with each orientation probability at least 1/3 in a uniform linear extension. This covers the s=2 split at integrity five, not the other integrity-five splits. The exhaustive checker is not yet a Lean proof.

## Reduction to finite type families

Let the named deleted vertices be 0,1. Relabel anchors so comparability, if present, is 0<1. For each residual component C use its full induced poset on C∪{0,1}, including the global comparison of the anchors if present. Distinct components overlap on the anchors only. The full poset, and likewise the restriction to the anchors and any selected components, is exactly the transitive closure of the union of these local restrictions. Indeed, follow a directed Hasse path in the full poset. A segment entering an omitted component and later leaving it does both through anchors. Replace that segment by the true global anchor comparison. Segments in retained components, including incidence to anchors, are included in their restrictions. Global Hasse edges with endpoints in a retained set remain covers in its induced restriction; thus each residual set is connected in its type's cover graph after removing both anchors. A singleton is connected, including when disconnected from both anchors. Enumeration may include additional types, which is harmless.

Every type is enumerated because every finite poset admits a topological labeling; recursive enumeration explicitly considers all subsets of forward arcs on 3–5 vertices, takes closure, tries all admissible named anchor placements, filters induced residual cover connectivity, and quotients by relabeling nonanchors. Two copies of the same local type can be interchanged by a global order automorphism fixing all other vertices, so any cross-copy pair of corresponding vertices has exact half. Thus retain only distinct types.

For optional robust pruning use Zaguia's very-good-pair criterion (or dual): two incomparable vertices with identical strict downsets and both differences of their strict upsets chains imply the existence of a balanced pair. This is Theorem 2 / Definition 5 in [Zaguia, arXiv:1610.00809v3](https://arxiv.org/abs/1610.00809). In an induced set of one or two types plus anchors, if the pair are nonanchors with identical strict relation to each anchor, the qualification persists globally: for every omitted vertex, a directed Hasse path to/from either chosen vertex must pass through an anchor; the other vertex can use the same anchor. Thus omitted vertices add identical memberships to downsets/upsets and don't change either difference.

## Exact robust comparisons and final count

Fix an order of the anchors and real anchor coordinates 0<x<y<1 in the order polytope. Denote the gap lengths by a=x, b=y−x, c=1−y. In any chosen group of components, count linear extensions by anchor placements. Every extension with g=(g0,g1,g2) nonanchor labels in its three gaps contributes volume a^g0 b^g1 c^g2/(g0!g1!g2!) in that group. For any event u<v among that group's labels or anchors retain only extensions satisfying u<v. Conditional on fixed anchors, distinct groups factor: possible cross-group comparabilities all follow from comparisons with anchors. The same factorization makes a robust pruning test: if a fixed pair is balanced in every nonempty anchor-order/gap-count fiber of a selected group, coefficient by coefficient its event volume lies between one and two thirds of all group volume for every anchor coordinate. Multiplying by all omitted group volumes and integrating preserves the guarantee. This argument works for a pair selected in either one or two components, including anchor endpoints.

After rejection by all such tests, enumerate every clique of remaining distinct types in the allowed coexistence graph. This requires 1,101,203 families with incomparable anchors (max seven blocks) and 93,225 with ordered anchors (max six blocks), including the empty case. For each family enumerate pairs by local groups of one or two types plus anchors. For its event replace that group's total volume polynomial by its event volume polynomial, multiply by all other group volumes, and integrate over the two anchor orders (only one if anchors ordered). The simplex integral of a^A b^B c^C is A!B!C!/(A+B+C+2)!. This is also exactly multinomial interleaving counts independently within each of the three gaps. Both numerator and denominator have the same positive factors; compare integer totals via D ≤ 3N ≤ 2D. All families either found an incomparable balanced pair or had no incomparable pair. The empty family resolves directly. For a given local group appearing in the search, the checker marks all and only pairs incomparable in that group; by restriction equality, any pair incomparable globally is on that list in some group. Comparing exactly against its true orientation count is therefore sufficient.

The C++ checker scales every local polynomial by that group's number of nonanchors factorial (≤6!), to make all coefficients integers. For one family it multiplies these scales and cancels the full (A+B+C+2)! denominator; thus each accumulation is bounded by 23!·6!·6^7 (looser than needed), below 2^100. The largest local coefficient scale is 6! and local table counts are bounded by 8!, so preliminary int products are safe. Tables have at most 28 orientation columns for eight local vertices, plus one total. Fixed array side 24 exceeds the maximum of 21 nonanchors. Compilation with C++17 signed __int128 handles all exact values.

## Reproduction

The companion /tmp files are `vi5_two_anchor_robust.py`, `vi5_two_anchor_conditional.py`, `vi5_two_anchor_export.py`, `vi5_two_anchor_census.cpp`, `vi5_two_anchor_gap_replay.py`, and imported same-directory `vi5_robust_types.py`.

```sh
python vi5_two_anchor_export.py
g++ -O3 -std=c++17 vi5_two_anchor_census.cpp -o vi5_two_anchor_census
vi5_two_anchor_census <vi5_two_anchor_data0.txt
vi5_two_anchor_census <vi5_two_anchor_data1.txt
python vi5_two_anchor_gap_replay.py
```

The C++ runs printed `1101203 1101203 max blocks 7` and `93225 93225 max blocks 6` (checked and resolved). No use of floating-point or random data in the exhaustive proof. The separate replay samples exact cross-checks against a direct ideal DP.
