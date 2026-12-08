# A minimum counterexample to the symmetric Grundy bound is 2-connected

December 8, 2026. Written structural reduction plus exact small-graph check. Let g denote total Grundy domination, and F(t)=(t+1)(t+2)/2. The proposed all-graph bound is |V(G)|≤F(g(G)/2) for finite nonempty C4-free graphs of minimum degree at least two. If it fails, a counterexample of minimum order is 2-connected. The 2-connected case remains open. Dependencies: the separately reviewed pendant-cycle reduction [#387](https://github.com/derekblair/math-proofs/pull/387), and the double-subdivision closure lemma reproduced below. No Lean, novelty or merge claim.

## Concatenation and small pieces

Deleting rows from a legal sequence preserves legality of the kept rows in the original graph; earlier covered sets can only shrink. To concatenate when an old witness column is already covered, discard the step that becomes illegal. An illegal step adds no coverage, so omitting it does not affect later covered sets; only one step can fail on account of a single precovered column (only its original first covering step could have gained from it). The following bounds refer to maximum legal sequences in the pieces, and |H| means order. Any smaller admissible piece satisfies the conjectured bound by minimality. If a connected such piece has g≤3, then |H|≤floor(F(3/2))=4. Minimum degree and absence of C4 force it to be a triangle: order ≤2 is impossible and at order 4 either a shortest cycle has length four or a fourth vertex must meet at least two members of a triangle, creating a four-cycle. For the triangle g=2.

## Bridges

Disconnected G cannot be minimal: g is additive and F(a+b)−F(a)−F(b)=ab−1≥0 when a,b≥1. Thus assume G connected.

Suppose a bridge exists. Extend it into a maximal path of bridges whose interior vertices have degree two and endpoints degree at least three (following degree-two vertices cannot close a cycle across a bridge or end in a leaf). If the path contains two consecutive interiors u,v on x–u–v–y, suppress both and add xy. The smaller graph is simple and C4-free because this is a bridge path; its minimum degree is unchanged on surviving vertices. Double subdivision preserves skew zero forcing number: in any skew-closed set, the degree-two rows force membership of u equal to y and v equal to x. At all surviving original rows the closedness tests then coincide exactly with the shorter graph. Projecting any seed set by u↦y and v↦x preserves its forcing property without increasing size; lifting an original seed set preserves forcing in the other direction. Lin’s identity g=N−Z_skew gives g(G)=g(shorter)+2. The extra two vertices fit because F(t+1)−F(t)=t+2≥2. This is Cleveland's earlier reduction; it is not a new lemma here.

Thus only a one-edge or two-edge bridge path can remain. Split off the endpoint pieces A,B (remove the one internal vertex in the two-edge case). Both are smaller connected admissible graphs. If either is a triangle, it is a pendant cycle with a bridge tail, excluded by #387. So a=g(A)/2 and b=g(B)/2 are at least 2. For a one-edge join, concatenate A then B: only the B endpoint can be already covered, so lose at most one step. The slack
`F(a+b−1/2)−F(a)−F(b)=ab−(a+b)/2−13/8`
is ≥3/8 by monotonicity on a,b≥2. For a two-edge join, no original witness in B can be contaminated by the A sequence because the only intervening neighbor is the new interior. The whole sum is usable, and F(a+b)−F(a)−F(b)=ab−1≥3 pays for the one new vertex. This excludes every bridge.

## Articulations

If z is a cut vertex of the now bridgeless G, group the components of G−z arbitrarily into two nonempty sides and restore z to each induced piece A,B. Both are connected, smaller and admissible: each component has at least two edges from z, else its only edge from z would be a bridge. If either piece is a triangle, it is a pendant triangle at z, already excluded. Again a,b≥2.

Take an A sequence omitting z as a selected row, losing at most one relative to g(A). Then append the B sequence. No B witness except z can be already covered, so loss at most one more. The resulting lower bound on g(G) is 2(a+b−1). Since |G|=|A|+|B|−1, the slack allowance is
`F(a+b−1)−F(a)−F(b)+1=ab−a−b−1`.
By symmetry assume a≤b. For half-integer a,b≥2 this is nonnegative except (2,2) and (2,5/2): if a≥5/2 it is at least 1/4, and if a=2,b≥3 it is b−3≥0. At (2,5/2), integer orders give |A|≤6 and |B|≤7, hence |G|≤12≤F(7/2)=99/8. At (2,2), |G|≤10 suffices for F(3)=10 unless both pieces have order six. In that last case, the exact lemma below supplies an optimal A sequence avoiding z, so g(G)≥7 and F(7/2)=99/8≥11=|G|. This proves the reduction.

## Exact bounded lemma and replay

Every connected bridgeless C4-free graph of order six, minimum degree at least two and g=4 has a length-four legal sequence avoiding any prescribed selected row z (z may still be a witness). Run `node research/grundy-2connected-core/verify.mjs` from the repository root. It enumerates all labeled graphs of orders three through six, rejects low degree, C4 (a pair with two common neighbors), disconnectedness and any bridge. For each relevant six-vertex graph, it checks all six rows with exact covered-set DP. The counts are 448 admissible bridgeless graphs up to order six, 420 order-six g=4 and 2,520 forbidden-row checks. Additional exact integer arithmetic checks 3,003 half-integer pairs for each capacity expression; the inequalities above are symbolic for all sizes. No independent review or Lean on this draft yet.

Background: [Brešar–Henning–Rall’s 2016 question](https://arxiv.org/abs/1601.07525), [Lin’s skew-forcing duality](https://www-math.nsysu.edu.tw/~chlin/Publications/Articles/ZGrundy.pdf), and [Ansill et al. on failed skew zero forcing](https://www.sciencedirect.com/science/article/pii/S0024379516302816). A targeted search did not settle priority for this specific reduction. The statement here is about the proposed finite strengthening, not a new answer to the historical question.
