# Exact order-64 extension beyond locally Wagner links

**Scope.** Let G be K4-free on 64 vertices with Δ(G)≤12, and let F≤G
be a nonempty subgraph whose nonisolated vertices have F-degree ≥8
and whose every edge has F-codegree exactly three. If either

1. G-codegree also equals F-codegree on every F-edge, or
2. F is 8-regular on its nonisolated vertices,

then G has an ambient-free 13-set. This does not handle every
order-64 graph. The purely local transfer below is analytic;
the remaining locally Wagner case with equal ambient codegrees
uses the exact companion `square34.py`.

Use the same anchor mechanics as in the corrected H13≥65 proof
and the strengthened 34-residual lemma in SQUARE34.md: a retained
active x in a 34-vertex residual cannot lose five F-neighbors,
else free9 is forced. More generally, in the colorable bad residual,
the two ambient-lone-augmented colors have min degree≥6. Thus
d_R(x)+ℓ_R(x)≥12, where ℓ counts ambient lone edges. It follows that
d_{G−R}(x)≤d_G(x)+ℓ_R(x)−12≤12−d_F(x).
We may use either of these criteria to show free9. Any 35-residual
containing an active also gives free9 by the corrected H13 proof.

## Main star

At center b take a G-independent J of size four in N_F(b).
Choose one q∈J to reserve, take b and other three J vertices as
anchors, and retain J at b. At a leaf a put
d=|N_G(a)∩N_G(b)|≥3. Retain b and an independent set of size
r=max(0,5−d) among F-neighbors of a outside {b} and the common
ambient neighborhood. There are at least 7−d available whenever
needed, so for d=3 at least 4, for d=4 at least 3; remove any one
prescribed forbidden vertex z and still find the required independent
pair or singleton. The budget is at most
4+(12−4)+3(12−1−5)=30. The vertex q always survives, because all J
vertices are mutually G-nonadjacent. The center b and all ambient
common neighbors of the F-edge bq are deleted, giving at least
4 F-neighbors of q outside the residual.

If d_F(q)≥9 this already violates the crossing bound above, so
one finished case is any independent four-set in a center link
containing a high-F-degree vertex. Alternatively take x in the
center link and two different neighbors a,q of x there, with z
another common F-neighbor of a,q in the F-link of x besides b.
Then z is outside the center's F-link: x has just three F-neighbors
in that link, and these are mutually independent. Also z≠b.
Choose the above leaf retention at a avoiding z, so z is
deleted; if z is G-adjacent to b, it is deleted there anyway.
Then q loses at least five F-neighbors, which forces free9.

When x has degree eight, its cubic triangle-free F-link is either
cube or Wagner, by the common two-square classification (see
SQUARE34.md before using the independence-at-most-three condition).
In either graph, among the three neighbors of b in that link
some pair has a common neighbor other than b: in cube every pair,
in Wagner two of three (directly C8 plus opposite chords).
These three neighbors are exactly x's neighbors in the center's
F-link. Thus a and q with the needed z always exist when d_F(x)=8.

## Proof in scope (1)

All F-links agree with the corresponding ambient induced graph
by common-neighbor equality and are cubic. Suppose there is a
center whose link is not Wagner. If it is cube, every vertex belongs
to an independent four-set (one side), so a high-F-degree neighbor
already triggers the first star. Else choose any x in the cube
and two neighbors a,q given by the previous paragraph, of degree8
at x. Those vertices lie on the same side and extend to independent
J of four. The second star works.

If center b has F-degree ≥10 (its cubic link has even order),
then every neighbor in its link extends to an independent four-set:
outside the link vertex's closed neighborhood are ≥6 vertices,
so R(3,3)=6 gives three independent ones. If any neighbor is
high-F-degree this gives the first star. Otherwise all neighbors have
degree8. If the center link has ≥12 vertices, choose any x in it:
the closed union about its three neighbors has at most
3+1+6=10 vertices, so extend those three independent neighbors
to J4. For order exactly10, if there is a square choose x on
it; the analogous union uses at most 9 vertices due overlap
at the opposite corner. If the cubic order-ten link has girth
at least five, the radius-two ball of x consists of x, its three
neighbors a,q,c, and the six distinct children of those three.
The two children of c are nonadjacent to each other and to
a and q by girth. Thus any pair a,q of the three neighbors
extends to J4 by using the two children of the third. In all
cases take a,q for which the extra z exists in the degree-eight
link of x. This finishes the second star. If every active link
is Wagner, use SQUARE34.md rather than the star.

## Proof in scope (2)

If any F-link is cube, its two four-vertex sides are independent
even in the ambient center link: any two vertices on the same
side share an F-neighbor within the link, so adding their edge
would make a K4 with that neighbor and the center. Choose a,q
from a good pair in the link of any x on the other side and
apply the main star. Its deletion estimate only requires
ambient codegree at least three, not equal to three.

Now every F-link is Wagner. Each ambient induced graph on an
F-neighborhood equals its F-link, since any nonedge of a Wagner
graph has a common Wagner neighbor; adding it gives a K4 with
the center. If ambient codegrees all equal three use SQUARE34.md.
Otherwise choose an F-edge with an extra ambient common vertex,
and any F-common vertex p of that edge. Every edge of a Wagner
graph lies in some induced square (by C8 plus opposite chords),
so in link of p choose one containing the specified edge, and
retain matched vertices as usual. These four active vertices
survive since that root link is ambient-induced.

Write c_G=the sum of the four ambient edge codegrees of the
square; each of these codegrees avoids any retained triple
and belongs to the corresponding intersection of deletion
blocks. Let M_G be the set of ambient square cones and M_F the
F-cones. Then c_G=12+e for e≥1, and |M_F|≤2 (use the common
neighbor bound of two nonadjacent vertices in a Wagner link at
an anchor). Every cone in M_G outside M_F contributes at least
two of the e excess incidences: it misses an F-edge to at least
one anchor, and then both of that anchor's two incident square
edges count this cone as ambient but not F common. Therefore,
writing t=|M_G∖M_F|, e≥2t; and e−t≥1, whether t≥1 or t=0.
The exact square union inequality gives total deletion at most
4+4(12−3)−(12+e)+(2+t)=30−e+t≤29. The four matched
F-active vertices survive. Choose a 35-residual containing one,
get free9, and glue four anchors.

The used codegree3 implies cubic F-links directly. Whenever
the input is a minimal triangle-Ramsey core with *all* F-codegrees
at most 3, Seymour's triangle inequality forces them all to
equal 3, so the applicable scopes as stated can be recognized
via that upper bound. Other order-64 cases and orders 61–63
are not claimed here.
