# The case of two heptagons

**Theorem.** Every finite simple connected cubic graph polyhedrally
and cellularly embedded in the projective plane with all facial
degrees at least five and total large-face excess
`R = sum_{d>=7}(d-6) <= 2` contains a simple cycle of length
8 or 16. There is no order or edge-width restriction. The case
R<=1 is proved in FOUNDATION.md. At R=2, an octagonal face gives
an 8-cycle; the proof below handles the only remaining possibility,
two heptagons. No claim is made for general R.

Write P,H for vertices of degrees 5 and 6 in the simplicial dual
triangulation, and let B1,B2 be the two degree-seven vertices.
Assume there is no simple cycle of length 8 or 16. By Euler
there are eight P. Adjacent P would give an 8-cycle, so they are
independent. No heptagon touches three P: those three P and their
heptagon would form an induced four-face star of boundary length
`7+5+5+5-6=16` (gluing details in FOUNDATION.md). Therefore there
are at least 36 P–H edges, and there are at least twelve H since
each H sees at most three P in its cyclic link.

Use the following previously proved facts from FOUNDATION.md.
Every contractible nonfacial dual triangle contains a heptagon.
Given an essential triangle C, every other essential triangle
shares a vertex with it. A clean H touches neither heptagon; a
dirty H touches at least one. A far vertex lies outside N[C].
Any far clean H has three H neighbors with exactly two P each.
All these H supports are distinct across the far clean H. A
support is either outer near (in N[C] outside C) or dirty.
With no essential triangle we may take N[C] empty. For any
essential C, if it contains j heptagons, `|N[C]|<=9+j` and
`|N[C] outside C|<=6+j` by the six facial incidences around C.

## Both heptagons cannot have essential triangles

If an essential C contains both heptagons, all dirty H are near.
There are at most nine near H among at most eleven near vertices,
and at most eight outer-near supports, giving at most two far H.
This contradicts at least twelve H.

Now suppose each heptagon belongs to some essential triangle, and
choose such a C through B1. It excludes B2 by the previous case,
but B2 is outer-near since its essential triangle meets C. Any
such B2 has at least three near neighbors: choose a neighbor on C
and take the two distinct third vertices of the facial triangles
of that edge. Thus at most four dirty H are far, since any far
dirty H must touch B2, not B1. There are at most eight near H:
N[C] has at most ten vertices including both heptagons. Let h
be the total H count. The total defect, summing 3 minus the
number of P neighbors of each H, is at most `3h-36`.
The far clean H, numbering at least h-8-4, have three distinct
supports of defect one each, so the total defect is at least
`3(h-12)`. Equality is necessary and in particular there
are exactly eight near H. Then no P is near, implying B1 has
no P neighbors and there are at least 38 P–H edges. This
contradicts the defect bound.

## Contractible triangles through exactly one heptagon are impossible

Use the collar from FOUNDATION.md: on the two sides of a
contractible nonfacial triangle, the collar lengths S and S'
are both at least six, and at a vertex v the complementary
attachment distances r and r' between its two edge rungs obey
`r+r'=degree(v)-2`. Distinct projective collar vertices are
guaranteed by the covering argument there.

If the triangle has degrees (7,6,6), the collar lengths are
6 and 7. The interior graph on the 6-side is maximal planar:
the interior edge count is `3m-6` on m>=3 vertices. All
neighbors of a boundary vertex lie on the triangular outer
face of this interior graph (an edge to the original boundary
enters from the outer face); thus its r is at most three. At
least one r equals two, since the three r sum to six and
otherwise all are odd. If the corresponding v has degree six,
take the four-edge complementary arc on the 6-side and the
two-edge short arc on the other. If v has degree seven, take
the two-edge short arc on the 6-side and four-edge complementary
arc on the 7-side. In either case the two rungs complete an
8-cycle.

The remaining degree type with one heptagon is (7,6,5), as P
are independent. Its two collars both have length six. Use
its actual triangular disk side on the projective plane.
As in FOUNDATION.md the interior-induced graph is maximal
planar, and its outer triangle C' is nonfacial: if there were
only three interior vertices their total degrees would be
`6+2*3=12<15`; with more vertices the outer triangle
separates them from the original boundary. Thus C' is a
contractible nonfacial triangle strictly inside the first
disk. It must contain the other heptagon since it cannot
have all small vertices. By the preceding case, it again
has degree type (7,6,5), hence both collars have length six.
Its actual triangular disk is the nested disk inside the
first, with no further heptagon in its interior. Applying
the same inner-triangle argument there gives a contractible
nonfacial triangle with all small vertices, impossible.

## The heptagons are not adjacent

Suppose B1B2 is an edge. Every H neighbor of B1 must also
see B2: otherwise B2,B1,H induce a three-face path, whose
disk boundary is `7+7+6-4=16`. The same holds with their
roles swapped. B1 has at least four such H neighbors, since
it sees B2 and at most two P.

A nonfacial triangle with both heptagons and an H must be
contractible (both heptagons cannot lie on an essential
triangle). Its total collar length is fourteen, and a side
of length six is impossible. Indeed its maximal interior
graph would give the inner outer triangle with all vertices
of degree at most six, since the other lifts of the two
heptagons are not adjacent to the chosen lift of C. Every
vertex of that inner triangle is adjacent to a vertex of C
by the external incident triangular faces. As in FOUNDATION.md,
the inner triangle projects injectively to a contractible
nonfacial all-small triangle, a contradiction.

Thus both collars have length seven. At a heptagon their r
values sum to five. Values two and three would yield an
8-cycle using the two-edge arc on one collar, the four-edge
complement of the three-edge arc on the other, and the two
rungs. So the values at both heptagons are one and four.
Now put B2 in position 0 in the seven-cycle link of B1.
A common H in positions 1 or 6 could make a facial triangle.
One in positions 3 or 4 would instead give a nonfacial
triangle with r values two and three at B1 (the r values
are one less than the two link distances). That is
impossible. Hence the at least four common H fill precisely
positions 1,2,5,6. The remaining positions 3,4 must both
be P, contradicting independence.

## Finishing with the chordless heptagon

The heptagons are nonadjacent. A contractible nonfacial
triangle would have to contain exactly one of them, already
excluded. Not both heptagons can belong to essential
triangles, so at least one, say B1, belongs to no nonfacial
triangle and has a chordless seven-cycle link.

Its link contains only H and at most two independent P.
If a P sits at position 0, then positions 2,3,4,5 form a
four-vertex path with at most one other P, so there is a
consecutive H pair. Those two H and the first P induce
an edge plus isolated vertex in the chordless link. With
B1 they give an induced facial triangle and leaf of boundary
`7+6+6+5-8=16`, impossible. Thus all seven neighbors of
B1 are H. No P can see any of them: if p sees a neighbor
w of B1, for each cyclic neighbor x of w around B1 the
facial triangle B1,w,x plus p would be a forbidden
triangle-and-leaf patch unless p sees x as well. Propagation
around the link would give p at least seven neighbors, more
than its degree five. Call these dirty H sterile, in the
sense that they have no P neighbors and cannot be supports.

If B2 belongs to an essential triangle C, it excludes
B1. Any far H adjacent to B2 is impossible by definition
of near. Thus any far nonsterile H is clean, and there
are at most seven possible supports outside C in N[C]
(the other dirty H are sterile or near). That allows at
most two far clean H. With at most nine near H because
N[C] includes B2, at most eleven H can see any P. But
there are at least 38 P–H edges since B1 has zero P, so
at least thirteen H must see some P. This contradiction
shows B2 also has a chordless link, and the propagation
argument applies to both heptagons.

Finally, all 40 P–H edges must then meet clean H, forcing
at least fourteen clean H. If there are no essential
triangles, there are no eligible supports, impossible.
Otherwise fix any essential triangle C. It contains
no heptagon, so at most nine clean H are near and at
most six supports are outer near. With dirty supports
sterile there are at most two far clean H, giving at
most eleven in all. This is again a contradiction.

The integer/finite parts are independently checked by
`check-two.py` and `check-foundation.py`. Embedding and
topological arguments are written, not Lean-verified.
