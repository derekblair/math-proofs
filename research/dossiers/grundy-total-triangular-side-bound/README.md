# Sharp triangular bound for one side of a Grundy total domination instance

December 8, 2026. Let G be a finite C₄-free bipartite graph with sides A and B. Suppose every vertex of B has degree at least two (isolates in A are allowed). Let r be the maximum length of a legal open-neighborhood sequence using selections only from A. Then

    |B| ≤ r(r+1)/2.

For r≥2, equality holds exactly when deleting the isolates in A gives the graph obtained by subdividing each edge of K_(r+1) once, with B the subdivision side. For r=1, equality means a single witness-side vertex, which may have any degree at least two. Reference point: [Brešar–Henning–Rall](https://arxiv.org/pdf/1601.07525), §8 and Question 1. This is a strengthening of draft #375, not a change to its reviewed pin. A bounded literature check did not locate the exact capacity and equality statement; no priority claim.

## Induction

For any a in A, each b in N(a) has another neighbor a_b. These a_b are distinct and none sees any other b in N(a), by C₄-freeness. They can therefore be selected in any order with their corresponding b as witnesses. Hence deg(a)≤r. This applies also to every residual graph that has witness-side minimum degree at least two.

If B is empty, the bound is trivial. Otherwise choose a nonisolated a first. In the residual graph delete a and its covered vertices N(a). Every remaining vertex of B retains its entire neighborhood and still has degree at least two; remaining isolates on A's side are allowed. Any legal sequence in the residual is legal immediately after a in G, so its maximum length is at most r−1. Induction gives

    |B| ≤ deg(a)+r(r−1)/2 ≤ r(r+1)/2.

In particular this proves the bound by induction on r without any minimum degree condition on the selectable side.

## Equality

Drop selectable-side isolates. Suppose r≥2 and b=|B|=r(r+1)/2. The preceding inequality applied to every first choice forces every vertex in A to have degree r and every residual graph to attain equality at rank r−1. After choosing a, any other a′ loses at most one neighbor (C₄-freeness) and therefore remains nonisolated. Its residual degree is at most r−1, so it loses exactly one. Thus every distinct pair in A shares exactly one vertex of B.

Write h=|A| and d_b for degrees of witness vertices. The previous conclusions give sum d_b=hr and sum d_b²=h(h−1)+hr. Cauchy–Schwarz with b=r(r+1)/2 yields 2hr≤(r+1)(h+r−1), hence h≤r+1. The witness-side minimum degree gives hr≥2b, hence h≥r+1. Therefore h=r+1 and all d_b=2. The witness vertices are exactly the unordered pairs in A. Conversely their incidence graph realizes equality: select any r of its r+1 original points, each with the edge to the one omitted point as a witness; selecting all r+1 is impossible.

For the original minimum-degree-two class, apply the bound once to each side. Their legal maxima coincide by reversed witnesses (the original Proposition 8.3 / Theorem 8.4), and total Grundy domination is 2r. Hence

    N ≤ r(r+1)    and    γ_gr^t ≥ √(4N+1)−1.

This improves the constant in the universal lower bound of #375. One-side sharpness does not assert that the total-order bound is tight.

## Replay

Run `node research/dossiers/grundy-total-triangular-side-bound/check.cjs`. The author enumerator uses linear incidence families on two through five selectable labels, including residual-side isolates. It checks 2,733 families, 2,729 nonempty cases, 64 oriented equality cases (including the rank-one exception), and 758 dual-rank comparisons when both sides have minimum degree two, with 49,300 exact states. No Lean or merge claim.
