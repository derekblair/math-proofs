# Defect edge set bounds the cutwidth of an order-minimal EG counterexample

Let G be an order-minimal graph of minimum degree three without a cycle of
power-of-two length, with the secondary edge-minimality used for the
density census. Write h and ℓ for its high- and cubic-vertex counts and
d=ℓ−2h. Apply the centered-triangle construction (using Bisch's
common-neighbor lemma): contract the P pairwise disjoint centered
triangles to form the simple quotient Q. Each tile has two slots, and
each slot's external edge is good. All other quotient edges are defects.
Write D for the defect set and R for the set of uncontracted cubic
vertices, so |R|=ℓ−2P. We use the preceding census identities
2|D|=5|R|−2d+E and |D|≤14d, where E is the total high degree excess above
four. The result also accommodates P=0.

Claim: cw(Q)≤2|D| and cw(G)≤2|D|+2≤28d+2.

Proof. Let B=Q−D. Every edge of B has exactly one slot incidence on its
tail tile; its other endpoint is a high vertex, possibly another tile's
center. A k-cycle of B has k slot incidences; a tile touched by one or two
slots is active. Thus the active tile count q satisfies k/2≤q≤k.
At each active tile the two distinct cycle ports can be joined internally
by a path of length one or two, independently. At a nonactive tile both
cycle incidences meet the center and cost zero. Consequently the cycle
lifts to every length in [k+q,k+2q], including 2k. If P>0, any
minimum-degree-three subgraph of B has fewer vertices than G and
therefore contains a dyadic cycle by order minimality. Its double would
contradict the choice of G. So B is 2-degenerate. If P=0, B is edgeless.

Choose a 2-degeneracy ordering of B with vertices of R last; these are
isolated in B. For any vertex v outside R, let a≤2 be its good degree
toward later vertices and t be its defect degree toward later vertices.
The change in the Q cut size when passing v is
2(a+t)−deg_Q(v)≤2t, since deg_Q(v)≥4. Thus all cuts before R have
size at most 2|D|. Every later cut is incident only to ordinary cubic
vertices on its unprocessed side, hence has size at most 3|R|.
Distinct owners give P≤h, so |R|≥d. The census gives
2|D|=5|R|−2d+E≥3|R|. This proves the quotient bound.

To expand a tile, place its three vertices consecutively. For each vertex,
form the difference between its external edges to later and earlier blocks
of the order, and process vertices in nondecreasing order of that
difference. Negative increments precede positive ones, so any partial
cut within the tile crosses no more external edges than the larger of the
two block-endpoint cuts. There are at most two crossing internal triangle
edges. This proves the lifted bound. ∎

Corollaries: pathwidth is at most 28d+2 by the vertex separation
characterization (each prefix frontier vertex has a distinct crossing
edge incident to it). The balanced edge bisection is at most 28d+2. If
edge expansion is η (edges leaving S divided by |S| for 0<|S|≤|V|/2)
then d≥(η floor(n/2)−2)/28.

Caution: constant frontier by itself is not a finite-state size cutoff
for the dyadic property. Cycle C_n has cutwidth two and a fixed repeated
local block encoding; dyadic membership in that unary family is not
regular. An exact bounded-width cycle DP can instead store connectivity,
degree and total edge count; its counter is unbounded. This is an
algorithmic reduction, not elimination of the bounded-defect case.

Simplification (independent root check): no particular placement of R
is necessary, since its vertices have a=0 and degree three, so their
increment is also at most 2t. Moreover B on its high labels is the
subgraph of the Ducoffe–Dumitru 2-degenerate L2 projection M consisting
of L2 edges owned by centered pairs; extra vertices R are isolated.
This provides a second proof of its 2-degeneracy and attributes the
projection method (arXiv:2609.28594v1, Lemma 3.5). The direct proof above
also gives a check not relying on that lemma.

## Sharper defect-incidence bound (root's refinement)

In fact D has no edge between two high labels: original highs are
independent, and each external edge incident to a contracted slot is
good. Therefore a defect is either high-to-R or internal to R. Put
c=e_Q(H,R). Counting degrees of R and counting defects gives
c=2|D|−3|R|=2|R|−2d+E. In the B degeneracy ordering put R last.
For a prefix S of high labels the good-cut increment at v is at most
4−deg_B(v)≤deg_D(v); after S this good cut is at most Σ_S deg_D(v).
The defect cut is exactly Σ_S deg_D(v) (there are no other processed
vertices and no high-to-high defects); hence the whole cut is at most
2c. Once R starts, all crossing edges are in D, so the cut is at most
|D|. Thus:

    cw(Q) ≤ max(2c, |D|),
    cw(G) ≤ max(2c, |D|)+2 ≤ 20d+2.

For the final inequality, use |R|≤3E+6δ+4ℓ₀ and d=E+δ+ℓ₀ to obtain
2c=4|R|−4d+2E≤10E+20δ+12ℓ₀≤20d, and |D|≤14d.
Balanced cut, pathwidth and edge-expansion corollaries consequently
hold with 20 replacing 28.
