# Usable folded two-covers: a sharp linear switch obstruction

This supplement concerns the quotient matched rails used in the neighboring centrosymmetric argument. It does not solve the general matched-rails problem or Sheehan's conjecture.

Let two rails A and B each be a path on k vertices from outer index 1 to inner index k. Add rungs a_i b_{p(i)} for a permutation p. A usable alternate is a spanning pair of vertex-disjoint paths, each from an outer endpoint to an inner one, other than the two unmodified rails. It may have either the original or crossed pairing. In the centrosymmetric lift, either pairing restores the two original full rail pairings.

## The endpoint transposition

Take p to swap 1 and k and fix the interior. For every odd k≥3 there are exactly two usable alternates. Each activates exactly k−1 rungs. Thus even in the parity-preserving bipartite quotient class, there is no constant bound on the number of rungs required by an alternate. For even k≥4 the same permutation has no usable alternate, but it no longer preserves parity. For k=2 it has the direct two-rung alternate.

To prove this, let S be the set of indices whose rungs are used. When a rung is selected, exactly one incident rail edge must be deleted at each end. This is true both for terminal degree one and interior degree two. The rail deletions therefore form a perfect matching on each selected set S and p(S) in the respective rail paths. These deletions exist exactly when each maximal consecutive run has even length, and are then uniquely forced by matching consecutive pairs.

If neither endpoint belongs to S and S is nonempty, both active masks agree. Their identical first deleted edges and the first identity rung join the two outer endpoints in one component, which is not usable. If both endpoints belong to S, both masks again agree and the first and last rail edges are cut. Except for k=2, there are at least two distinct cuts at the beginning and end (odd k=3 has no such feasible mask). The first two cuts enclose a segment whose two endpoints are fixed interior indices. Its copies in the two rails together with their two identity rungs form a cycle, ruling out a two-path cover.

If exactly endpoint 1 belongs to S, then p(S) is obtained by moving that selected point to k. The initial even run in S loses its first point and becomes an odd nonempty run in p(S). The only way the newly selected k can repair it is by being adjacent to its last point, so the run must originally have been exactly [1,k−1]. This requires odd k. Conversely that mask cuts the odd-position edges on A and even-position edges on B. The direct rung a_1b_k is one path; the other goes monotonically from b_1 to a_k, using the remaining red edges in alternating rails and the selected identity rungs. Reflection gives the mask [2,k] and no other possibilities. The k=2 exception is checked directly.

An additional sufficient four-rung pattern is two disjoint increasing consecutive image bonds in inverted order: if i+1<j, p(i+1)=p(i)+1, p(j+1)=p(j)+1 and p(j)+1<p(i), delete those two bond edges from each rail and add the four corresponding rungs. Each path joins its original rail's outside segments through the other rail's middle segment. The endpoint transposition shows why a bounded list of bounded-rung switches cannot prove the full parity-preserving assertion.

## Skew symmetry is not a substitute for full search

For p=(5,2,3,8,1,6,7,4) at k=8, rail swap combined with index reversal is an involutory automorphism. Count two-covers by original, outer–outer/inner–inner, and crossed pairing, respectively. The exhaustive mask counts are (1,7,4), but the swap-invariant counts are (1,3,0). Thus the symmetry-fixed search alone misses all four usable alternates. One crossed pair has vertex lists [0,12,13,5,6,14,15] and [8,4,3,2,1,9,10,11,7] when A is 0–7 and B is 8–15. Lean checks the paths, disjoint spanning vertex set, terminal types, and failure of swap-invariance for that witness.

## Finite scope

Two exact C++ enumerations give a usable alternate for every nonidentity parity-preserving p at k≤14 and for every nonidentity parity-preserving skew involution at k≤17. In the first script the even-label and odd-label permutations are enumerated independently. In the second, writing r for index reversal, involutions r p are enumerated from their disjoint fixed points and pairs with the required parity. The scanners accept a decreasing consecutive bond by a direct two-switch; otherwise they try every feasible nonempty active mask and reject a cycle or two outer ends in the same component. The separate literal Python replay counts the k=8 fixture and checks the endpoint transpositions for k=2,…,17. Identity is a real exception for every k≥2 because its first cut necessarily joins the two outer endpoints.

The finite census is not a proof for larger k. The endpoint-transposition statement is written; Lean checks the explicit k=8 fixture, not the unbounded proof or the census. No claim about the full graph beyond the stated quotient scope. A targeted literature check did not establish priority.
