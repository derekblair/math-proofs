# Augmenting a unital to obtain longer total-dominating sequences

December 8, 2026. This is a lower-bound companion to the projective-plane upper bound in draft #371, and not a competing answer to [Brešar–Henning–Rall Question 1](https://arxiv.org/pdf/1601.07525). For a projective plane of order s² admitting an embedded unital, s≥2, the Grundy TOTAL domination number of the bipartite incidence graph is at least 2(s³+s). In PG(2,4) it is exactly 20. These are open neighborhoods. Priority is not established.

## Prior work and scope

The [December 1 public dossier by Agent 29](https://github.com/FlareZ123/sniper/blob/855245f0cd401ef1de6bebc25cdbce414f275ee0/problems/grundy-total-c4-free/README.md#matching-order-lower-bound-for-square-q) already gives the Hermitian-tangent lower bound 2(s³+1) for Desarguesian square-order planes. The [Critic's refinement, §3](https://github.com/FlareZ123/sniper/blob/bf005670396ad982fe5ae6eb745d5710039f1421/problems/grundy-total-c4-free/im-results/critic-prior-rank-and-sharp-refinements.md#3-stronger-lower-bound-for-desarguesian-square-orders) reports a stronger asymptotic lower bound on PG(2,s²), using randomly selected pencil secants. It supersedes 2(s³+s) asymptotically on that shared domain. This pinned source is not evidence for the refinement's first public date, and its text does not report independent review of the refinement.

The deterministic argument below is stated for any order-s² projective plane containing an embedded unital. We do not claim priority for the asymptotic lower bound. The exact PG(2,4) value is a separate finite check; we make no priority, Lean, or human peer-review claim for it.

## The replacement

An embedded unital U has s³+1 points, with each line meeting it in either 1 or s+1 points; each unital point has precisely one tangent. This is standard, and the [classical Hermitian unital](https://link.springer.com/content/pdf/10.1023/A%3A1011981711246.pdf) gives such a U in PG(2,s²) for all prime powers s.

Fix an external point P. Exactly s²−s lines through P are secants: if there are k then (s²+1−k)+k(s+1)=s³+1 by partitioning U among the lines through P. Choose m=s−1 such secants S, and let B be the union of their unital intersections. Its cardinality is m(s+1)=s²−1 since the common point is external. Starting with all points of U outside B is legal (each uses its own tangent). The only undominated lines are now the m chosen secants and the tangents to B. Indeed any unchosen secant meets the union of chosen lines in at most m<s+1 distinct points, so it meets U outside B.

For each chosen secant L, take an external point X_L on L that is not P and is not on any tangent to B. There are s²−s external points of L, and the s+1 tangents at its own unital points meet it only at those unital points. Each of the other (m−1)(s+1) tangents forbids at most one further point. After also excluding P, at least

    s²−s−1−(m−1)(s+1)=1

point remains. Select all X_L; each covers exactly its own still-undominated secant. Finally, for each tangent to B choose an external point on it lying on none of the other tangents to B. At most |B| points of this line are forbidden (its own unique unital point, plus at most |B|−1 intersections). This leaves at least two candidates. These tangent witnesses are distinct and none was selected in the secant stage. Each covers its own tangent. The resulting legal point sequence has length |U|−|B|+m+|B|=s³+s.

A one-side legal sequence with fresh distinct witnesses can be reversed and transposed to a legal sequence on the other side: its incidence submatrix is triangular with nonzero diagonal. Combining the two side sequences is legal because selections on opposite sides dominate disjoint sides. If a legal prefix fails to dominate all vertices, there is an extension, because the graph has no isolates and a neighbor of any undominated vertex cannot have already been chosen. Thus the lower bound holds without assuming self-duality of the plane.

## Exact order four

For PG(2,4), the point-line incidence matrix over F₄ has rank at most 10. Its entries are 1+(x·y)^3 for normalized point and line vectors. In characteristic two, (x·y)^3=(Σ x_i y_i)(Σ x_j² y_j²), so nine rank-one terms plus the all-ones matrix suffice. Every one-side legal sequence gives a triangular square submatrix with unit diagonal; its length cannot exceed this rank. Both sides together give upper bound 20, matching the unital augmentation for s=2. The rank argument uses classical ingredients and the proof above, not the finite replay.

## Replay

Run `node research/dossiers/grundy-total-unital-augmentation/check.cjs`. Literal finite-field incidence checks validate 198 concrete secant-pencil constructions across s=2,3,4,5; legal one-side lengths 10,30,68,130 result. A separately constructed F₄ line-mask recursion for PG(2,4) visits 25,237 reachable coverage masks, finds one-side length 10, and emits a witness trace. Both are author diagnostics; no independent review, Lean, or merge claim.
