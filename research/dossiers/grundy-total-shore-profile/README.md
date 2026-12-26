# Sharp leading constant at each fixed shore ratio

December 8, 2026. Fix 0<λ<1. Among C₄-free bipartite graphs of minimum degree at least two with prescribed shores of sizes a,b, N=a+b and a/N→λ, the minimum Grundy **total** domination number is

    [ 2√2 (√λ+√(1−λ)) + o(1) ] √N.

The same holds when the graph must be connected. In particular the balanced coefficient is **4**, distinct from the unrestricted coefficient 2√2. This concerns the class of [Brešar–Henning–Rall Question 1](https://arxiv.org/pdf/1601.07525), not the narrower regular class. The proof uses the random-priority estimate in [Cleveland's draft #374](https://github.com/derekblair/math-proofs/pull/374) and the triangular side capacity in [draft #376](https://github.com/derekblair/math-proofs/pull/376), but retains the two shore capacities separately. Targeted searches did not locate this profile; priority is not established.

## Removing a small exceptional part of each shore

Write r=γ_gr^t/2, the common one-side legal maximum, by the original Proposition 8.3/Theorem 8.4. Also Δ≤r by the alternate-neighbor construction. Call vertices high when their degree is at least D, for an integer 2≤D≤r. In a uniformly random order on one shore, keep vertices that are the first neighbor of at least one opposite-side vertex; the retained list is legal and covers the opposite side.

Conditioning on the priority of v, put x=1−priority(v). For each neighbor w the first-neighbor event has probability x^(deg(w)−1), and these events are independent because the competitor sets are disjoint in a C₄-free graph. For a high v the retention probability is at least

    β_D = 1 − ∫₀¹ (1−x^(r−1))^D dx
        = 1 − ∏_{i=1}^D i / (i+1/(r−1)).

Thus there are at most r/β_D high vertices on either shore. A vertex adjacent to a low-degree vertex w is retained with probability at least 1/(D−1), by considering that single witness w; there are at most r(D−1) such vertices on either shore. Discard highs and vertices adjacent to low-degree vertices. The survivors, called good, are low-degree and have all their original neighbors on the opposite high shore, so they still have degree at least two there. The number discarded from each shore is at most E=r/β_D+r(D−1).

For D=floor(r/ln² r) and large r, the product gives β_D=(1+o(1))ln(r)/r: its negative logarithm is H_D/(r−1)+O(1/r²), and H_D∼ln D∼ln r. Thus E=O(r²/ln r).

## Keep the two rank budgets

Let r₁ be the selectable-side maximum in A_high→B_good, and let r₂ be the maximum in B_high→A_good. Reverse the second block's witness pairs to obtain a legal sequence of length r₂ in A_good→B_high. Prepend this to the A_high→B_good sequence: A_good has no neighbor in B_good, so no witness of the second block is spoiled by the first. Hence r₁+r₂≤r, while the one-side capacity bound gives

    b ≤ binom(r₁+1,2)+E,
    a ≤ binom(r₂+1,2)+E.

The resulting finite lower bound on γ_gr^t is

    √[8(a−E)_+ + 1] + √[8(b−E)_+ + 1] − 2.

For the asymptotic lower bound it suffices to consider sequences with r=O(√N), since larger subsequences already exceed any fixed target coefficient. Then E=o(N), and the asserted coefficient follows separately on the two shores. The same reasoning establishes stability for the unrestricted minimum: a family attaining coefficient 2√2 must have one shore of size o(N), because √λ+√(1−λ)>1 at every interior ratio.

## Attainment with prescribed shores and connectivity

Take t₁ least with binom(t₁,2)≥b and t₂ least with binom(t₂,2)≥a. For an interior limiting ratio and sufficiently large a,b,

    t₁ ≤ b−t₂ ≤ binom(t₁,2),      t₂ ≤ a−t₁ ≤ binom(t₂,2).

Choose H₁ on t₁ vertices with b−t₂ edges and H₂ on t₂ vertices with a−t₁ edges, each by augmenting a spanning cycle. Subdivide all edges of each graph once. Orient their bipartitions oppositely, putting the original vertices of H₁ in A and those of H₂ in B. The disjoint union then has exactly the required shores a,b. Its Grundy total domination number is 2(t₁+t₂−2), by the ordinary subdivision formula in [draft #375](https://github.com/derekblair/math-proofs/pull/375). Add one edge across the bipartition between components. This bridge creates no cycle and preserves minimum degree.

Adding one edge increases the legal maximum by at most two. In a legal sequence of the augmented graph choose a fresh witness for each selection. At most two selected vertex/witness pairs use the new edge, one each way. Delete those selections; all others retain valid fresh witnesses in the old graph. Extend there to total domination if necessary. Thus the connected construction has γ_gr^t≤2(t₁+t₂−1), which has the claimed leading coefficient as t₁∼√(2b), t₂∼√(2a).

## Author exact controls

Run `node research/dossiers/grundy-total-shore-profile/check.cjs`. On 1,849 bridge placements in pairs of tiny subdivision components, both side maxima are independently recomputed over 364,674 covered-set states; the observed increase never exceeds two. A separate loop checks 11,991 exact shore pairs for feasible base edge counts. These are finite controls, not a check of the asymptotic statement by extrapolation. No independent review, Lean, or merge claim.
