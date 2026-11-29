# Cut dominance and parity constraints for arbitrary clean-site orders

Let M be finite simple and contain no simple C4 or C8. Fix ANY total
order, and a set B of s vertices of degree at most four. No layered
or acyclic pairing assumption is made. For each outside vertex,
pair its B-neighbors using disjoint pairs, leaving exactly one
unmatched if their number is odd. Each pair becomes a projected
edge of F on B. The matching projection is simple (two owners of
one pair give M C4) and C4-free. Indeed a projected C4 cannot reuse
an owner on incident pairs (disjointness); on opposite pairs,
the repeated owner meets all four B vertices, so it shares two
with a different edge owner, giving M C4. With all owners distinct,
the length-two expansions make an M C8.

## Local private syndrome at every cut

Write A and C for the two sets separated by any cut of the given
order, S=B∩A and T=B∩C. Every F edge across S,T corresponds to a
two-edge M path passing through its owner. At least one segment
of this path crosses A,C. No chosen crossing segments are
repeated: each actual neighborhood incidence was paired at most
once, and the projected paths use only these incidences. Therefore

  cutwidth_F(S,T) <= cutwidth_M(A,C).

Here each expression means the number of edges across the
specified cut, not a minimization over orders.

Choose the unmatched incidence at every odd B-owner on the T-side
whenever it has any B-neighbor in T. The odd owner contributes a
lost incidence in S precisely when its entire B-neighborhood lies
in S. Call the number of these owners o_private(S).
For the resulting F,

  Σ_(v in S)(4-d_F(v))
    = Σ_(v in S)(4-d_M(v)+d_{M[B]}(v)) + o_private(S).

Write E4(j) for the maximum number of edges of a simple C4-free
maximum-degree-four graph on j vertices, and gamma(j)=4j-2E4(j).
Let F[S] denote the
induced graph on S. Combining its edge bound and the cut injection:

  cut_M(A,C) >= gamma(|S|)
     - Σ_(v in S)(4-d_M(v)+d_{M[B]}(v)) - o_private(S).

This proves a local statement about odd owners trapped on one
side, not merely their total count. The pairing can be chosen
independently for each bound; no simultaneous matching choice is
assumed for different cuts. The symmetric inequality holds for T.

## Width-ten threshold for independent even supports

For independent degree-four B, there is no fixed incidence deficit,
so for any cut with six B sites on one side there must be at least
max(0,10-cut_M(A,C)) odd owners private to that side.

Elementary input: E4(6)=7, in fact the unrestricted C4-free edge
maximum is 7. If a six-vertex graph has a vertex v of degree d>=4,
its neighbors induce a matching, and each nonneighbor of v has at
most one neighbor in that set. For d=4 this bounds the edges by
4+2+1=7; for d=5 by 5+2=7. Otherwise maximum degree is at most 3.
A degree sum >=16 would imply either a 3-regular graph, exceeding
15 wedges, or (at 8 edges) degree profiles 3,3,3,3,2,2 and
3,3,3,3,3,1. The wedge counts are 14 and 15. Since two vertices
have at most one common neighbor, at most one vertex pair lacks
a common neighbor. Each odd-degree vertex must have a nontriangle
incident edge, as every triangle accounts for two such incidences
at a vertex and distinct triangles cannot share an edge
(C4-free). Any nontriangle edge is a pair without common
neighbors and can account for only two odd vertices. This
contradicts both profiles. Two triangles sharing just a
vertex, plus a leaf at a noncentral vertex, give 7 edges.

If all outside B-neighborhoods are even, the projection is
4-regular, so |B|>=13 by the wedge bound in F (and in fact >=15).
Use the cut immediately after the sixth member of B. There are
no odd checks and no other deficits, so its width in M is at
least ten. Thus no independent degree-four even support exists
in any M with an order of cutwidth at most nine. In general,
if |B|>=12, apply the bound separately to its first and last
six sites. Their private odd-check sets do not intersect
(all checked neighborhoods are nonempty). This gives at least
2*max(0,10-w) odd checks when every cut has width <=w, with
the stronger localization at both ends.

Sharpness is for graph orders, not an assertion about clean
2-in/2-out schedules. Each of the two 15-vertex 4-regular
C4-free literal graphs has cutwidth 10: verify.py checks the
exact subset recurrence
  dp(P)=max(cut(P,V-P), min_(v in P) dp(P\{v}))
and independently checks the recovered orders. Subdividing
every edge once preserves absence of C4/C8 and gives an even
independent support B consisting of the old vertices. Insert
each subdividing owner just before its later endpoint in the
order. Its insertion exchanges one crossing segment for the
other, without increasing maximum cut width; the verifier
explicitly checks the full subdivided order width 10. This
also proves that the width-nine rank claim below cannot
simply be extended to width ten.

## Boundary-rank consequence in an asynchronous interval

Fix any independent set I of degree-four sites in M and form
the binary incidence matrix with one column for each i∈I and
one row for each outside check site. In an order of width at
most nine these columns are linearly independent: a linear
dependence would be precisely a nonempty subset of I with
even neighborhood at every outside site (vertices of I have
no edges to that subset), excluded above.

If I is inside an interval of the order, restrict attention to
vectors annihilating all check rows inside the interval. Their
exterior syndrome map is injective by full column rank. In
particular this shortened interior-kernel dimension is at most
the number of distinct exterior check rows adjacent to I,
hence at most the sum of the two enclosing cut sizes. This
is a rank assertion about arbitrary asynchronous intervals.
There is no assertion that every long clean strip necessarily
creates such a dependence, or that the general Erdős–Gyárfás
conjecture follows.

Replay: python3 verify.py. No graph generator, Lean or remote
dependency. The accompanying C4-free graph6 strings are
checked as literal witnesses, not used as an exhaustive catalog
for any theorem here.
