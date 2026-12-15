# Where same-length witnesses must cluster in a cubic graph

## Theorem

Let G be a finite simple cubic graph, let L≥5 be odd, and suppose
G has neither an (L−1)-cycle nor a (2L−2)-cycle. Let H have precisely
the edges and vertices occurring on at least one L-cycle. Set:

- r=(L−1)/2;
- D={vertices of degree two in H}, Z=V(G) minus V(H);
- U=E(G) minus E(H);
- S={vertices on cycles of length at most L−3 entirely in H};
- R=2r in general, or R=r if L≥9 and G has girth at least L−3;
- W=N_R^H(S), including S.

Every v in H either lies on an L-cycle which contains a vertex
in D (hence is within distance r of D in H), or lies within
distance R of S in H.

## Proof

A turn is a pair of incident edges used together by some L-cycle.
An end of an edge is *flexible* if the edge can turn to either of
the two alternative edges there. A degree-three vertex of H has
exactly two or three turns: all three edges must be covered, so
at least two turns occur. At a two-turn vertex exactly one end
is flexible, and every observed turn includes it. At a three-turn
vertex all three ends are flexible.

Fix v in H. If some L-cycle through v meets D, the result holds.
Otherwise every L-cycle through v has all its vertices of degree
three in H. Consider such a cycle whose edges all have at most
one flexible end. It contributes at least one flexible end per
vertex, and each of its edges accepts at most one. Equality follows
since these counts have the same total. Thus every vertex on it is
two-turn, every edge has exactly one flexible end, and orienting
each edge away from its flexible end gives a directed cycle.
At any of these vertices the flexible outgoing edge is unique
in H, so two such directed cycles through v would be identical
(follow the unique outgoing successor until the first return).
But a degree-three vertex v is on at least two L-cycles, since
its distinct turns have distinct witnesses. Therefore at least
one L-cycle C through v has an edge e flexible at both ends.

For this e, at either end record the two possible choices as 0
and 1. The set of observed pairs has both coordinate projections
surjective, so a pair opposite to another pair is present:
any no-opposites subset of the 2×2 grid has at most two cells,
and if two, they share a coordinate. For example, C's pair itself need not have an opposite;
a three-cell table can have a corner with no opposite. Therefore
the proof allows that neither opposite witness equals C.

Take C1,C2 witnessing an opposite pair on e (one could be C).
Their union F is subcubic. If F had girth at least L−2, the
near-girth opposite-overlap lemma would give an (L−1)- or
(2L−2)-cycle inside F, contrary to hypothesis. (The supporting overlap lemma is proved below.) Thus
F contains a shorter cycle of length ≤L−3. Because F consists
of two L-cycles through an endpoint of e, every vertex of F
is within distance r of that endpoint inside H. The endpoint
itself is within distance r of v along C. This proves the general
short-cycle radius 2r.

### Sharpened radius at girth at least L−3

Assume L≥9 and let C1,C2 be the opposite pair just used.
Set L=2m+1. In their subcubic union every common vertex belongs
to a common edge. Let k count the common path components and
s count their edges in total. The common edge e where the turns
are opposite is one such component. If k=1 then their other
arcs give a (2L−2)-cycle, excluded. If k≥2, each of the k
exclusive paths of C2 joins two vertices of C1 and can be closed
by its shorter arc, which has length ≤m. Thus each exclusive
path has length ≥(L−3)−m=m−2, and

    2m+1 = L ≥ s + k(m−2) ≥ k(m−1).

If m≥5 this gives k≤2. If k=2, suppress the path interiors.
One obtains four branch vertices, with the green common
matching containing e. Both exclusive matchings connect the
two green pairs, since each together with green forms a
connected circuit. Upon removing both branch endpoints of e
the remaining paths cannot form any cycle: only the other
green path can connect the two remaining branch vertices.
Thus the short cycle in C1∪C2 meets an endpoint of e and hence meets C.
As a result its distance from v along C is at most r.

The only remaining case for L≥9 is m=4 (L=9), k=3. The
inequality forces s=3, each common path length one, and each
exclusive path length two. Regard the green pairs as three
clusters. Each exclusive matching connects these clusters in
a triangle, because its union with green is connected.
For each pair of clusters examine its red and blue paths.
Equal endpoints at both clusters give a 4-cycle; different
endpoints at exactly one give a 5-cycle using the green edge
there. Both are excluded by girth≥6. The endpoints therefore
differ at both clusters and the red and blue paths and the
two green edges give a 6-cycle. Applying this to a cluster
pair containing the cluster of e gives a short cycle meeting C.
Thus R=r also in this case.

## Quantitative consequences

Put B=2^(r+1)−1. Balls
in H of radius r centered at D have size at most B: the first
sphere has size at most 2, and each further step doubles it.
The theorem covers H by W together with those balls. Since
all edges of G omitted from H contribute two endpoint
incidences, |D|+3|Z|=2|U|. It follows that

    n − |W| ≤ B|D| + |Z| ≤ 2B|U|.

For a more explicit bound, every vertex of S has at least two
neighbors in S. A breadth-first tree rooted at an edge leaving
S adds at most 2^R−1 vertices within distance R of S.
Writing e_H(S,S^c) for the number of such edges,

    |W| ≤ |S| + (2^R−1)e_H(S,S^c) ≤ 2^R|S|.

If c_l(H) counts the l-cycles within H, then

    |S| ≤ sum_(3≤l≤L−3) l c_l(H).

In particular if the ambient girth is L−3, the number of
L−3 cycles in H is at least

    max(0, n−2B|U|) / ((L−3) 2^R).

The same bound holds with the total number of such cycles in G.
For zero omitted edges the formula is a linear lower bound on
that count at a fixed L. If there are no short cycles in H, it
instead reduces to the radius-r missed-edge bound n/(2B).

If only p vertex-disjoint short cycles can be packed in H,
take a maximal packing of size at most p. Every short cycle
meets a packed one, so S lies within radius r−1 of the union
of packed cycles. Bounding the radius-(R+r−1) neighborhood
of each packed cycle by (its length) × 2^(R+r−1) yields also

    n ≤ 2B|U| + (L−3) 2^(R+r−1) p.

These trade-offs are not a global Erdős–Gyárfás proof. In the
dyadic application L=2^j+1 under min-order hypotheses, witnesses
may occur at many scales, and for the relevant lower girths
the shorter cycles from this theorem need not themselves be
powers of two or support a repeatable descent.

## Supporting near-girth overlap lemma

If the union F of two L-cycles that use opposite continuations
at the ends of a common edge e has girth at least L−2, then
it has an (L−1)- or (2L−2)-cycle. Here L≥5 is odd. Use the
same notation m,k,s as above. If k=1 the result is immediate.
For k≥2 each exclusive path now has length at least m−1,
so 2m+1≥s+k(m−1)≥km. This forces k=2, and then s≤3.
Thus the weighted green common matching has lengths 1,t
with t∈{1,2}. The red and blue exclusive matchings have each
total length L−1−t and each crosses the green pairs.

If red and blue differ, the core is K4. There are two triangles
through each green edge; the pair through the weight-one
green edge has total length 2L−2t, and the other pair has
total 2L−2. Each triangle has length at least L−2. If no
triangle has length L−1, every triangle has odd length:
a pair of total 2L−2 must be {L−2,L}, and a pair of total
2L−4 must be {L−2,L−2}. For t=1 the red-plus-blue sums in
all four combinations are then even, forcing equal parity
of the two red lengths, contradicting their odd sum L−2.
For t=2 take a single red edge. Its two triangles use
different green weights and different blue edges. To give
odd triangle lengths the two blue weights must differ in
parity, contradicting their even sum L−3.

If red and blue agree in pairing, the two exclusive digons
have total length 2(L−1−t) and each length at least L−2.
Hence t=1, both digons have length L−2, and the two blue
weights are the two red weights in reverse order. The two
off-diagonal quadrilaterals therefore have even lengths
2+2r1 and 2+2r2, where r1,r2 are the red weights. Each is
at least L−2, hence at least L−1; their sum is 2L, so one
has length L−1. All weighted circuits cited are literal simple
cycles upon expanding their paths, which have disjoint interiors.

## Exact two-length overlap obstruction

For any L=2m+1≥7 start with four branch vertices a,b,c,d.
Use common paths ab of length 1 and cd of length 2, and
two parallel paths of length m−1 joining a to c, plus two
parallel paths of length m−1 joining b to d. All paths have
disjoint fresh interiors. The resulting literal graph is
simple because m−1≥2, and subcubic. The graph has 2L−5 vertices
and 2L−3 edges. Select one path in each parallel pair for
each of two witness L-cycles, using complementary choices.
These L-cycles share both common paths, and have opposite
continuations at both endpoints of ab.

The weighted branch core has exactly six simple circuits.
There are two digons (the parallel pairs), each of length
2(m−1)=L−3, and four quadrilaterals (one choice from each pair
with both common paths), each of length 1+2+2(m−1)=L.
Their expansions are all the graph's simple cycles; suppressing
the degree-two interior vertices takes any simple cycle to one
of these six core circuits. Therefore the exact spectrum is
{L−3,L}; in particular neither L−1 nor 2L−2 appears. At dyadic
L=2^j+1≥9 the literal subcubic graph avoids all dyadic cycles
(not a counterexample to EG, because its path interiors have
degree two). It falsifies any attempt to force a further
length solely from this opposite-turn near-overlap at girth
L−3, but does not rule out stronger results using full cubic
degree and coverage.

Run OBSTRUCTION-REPLAY.py for literal graph, cycle, and turn checks.
