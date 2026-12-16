# The 21-defect case is also impossible

A 683-edge square-free Q8 graph has at least **23 even squares**.
This strengthens the [21-square bound](DEFECTS-21.md); it is still not
an unrestricted 683-edge exclusion, or a Lean formalization. Use the
same cochain, parity and field identities from the previous notes.

## Only one shape can survive the parity checks

Suppose the defect weight is 21. The defects cannot share a vertex.
Choose opposite facets with nonzero restrictions and write their
weights in increasing order. A weight-13 Q7 cocycle is impossible:
a common vertex gives a direction-cut weight, whereas a split with
both facets nonzero can only give (5,5) with three crossing squares
or (5,8) with zero crossing squares. In the first case a Q6 cut of
size <=5 would have to be empty although the crossing set has odd
size and the sum of two singleton repairs has even size. In the
second case the restrictions would be equal, a contradiction.

A Q7 cocycle of weight 14, if it exists, has a three-edge repair.
There is no common-vertex case. With a split in Q6 the possibilities
are (5,5), (5,8), (5,9) with respectively four, one and zero crossing
squares. For (5,5), the crossing cochain differs from the two
singleton repairs by a cut of size <=6. In Q6 such a cut is either
empty or a vertex star (the induced-edge bound gives at least ten
for smaller shores of size two or more). It cannot be empty due to
the four crossing squares, so one additional vertical edge repairs
it. For (5,8), weight 8 in Q6 has a two-edge repair: it is a
two-direction cut at a vertex, or it splits into two weight-4
edge stars in Q5 with zero crossing squares. The cross correction
differs from the singleton plus two-edge repairs by a cut of size
<=4, hence no cut correction is needed. In (5,9), zero crossing
squares would make the unequal restrictions equal.

Back in Q8 the possible pairs are (6,6), (6,10), (6,12), (6,14),
(6,15), (10,10); (6,15) is impossible with no crossing squares.
The crossing correction as in DEFECTS-21.md is a cut in Q7.
For (6,6) the cut size is <=11, so empty or singleton and the
repair has at most three edges. For (6,10) the cut has even
size <=8, so it must be empty, incompatible with five crossings.
For (6,14) and (10,10), the one crossing square plus the indicated
four facet repair edges makes an odd nonempty cut of size <=5.
Finally for (6,12), if the weight-12 facet has a two-edge repair
then the cut has size <=6 and is empty, giving a three-edge repair.
Otherwise the weight-12 facet is the three-direction cut at a vertex
in Q7 (see the proof of the weight-12 classification). The cut has
odd size at most seven and must be a singleton star. Consequently
the three crossing edges and four projected facet edges are
all distinct and incident to its distinguished vertex. In Q8 the
repair consists of a vertical edge xy with one horizontal edge
through x and three through y, all in distinct directions.

Repairs of at most three edges are already excluded for 683 edges.
It remains to exclude this five-edge shape.

## The five-edge shape cannot repair a 683-edge graph

Let S be the odd-square graph obtained by the repair. Since its
size is at most 682 and it differs in five edges, the possible
sizes are 678, 680 and 682. The 680 case is four additions and one
deletion: it is treated after the 678 case.

If |S|=678, all five toggles are additions to S, four at y. Any pair
of addable neighbors of y has exactly one outer edge in the square
on their directions. Moreover no addable neighbor can use a direction
already retained at y, since that square would then have at least two
retained edges in S. Put d=d_S(y); we have d>=2 by vertex flipping.
If d>=4, the four neighbors have degree at most 3 by the addability
degree-sum bound, so flipping them (an independent same-parity set)
would improve by at least eight. If d=3 at most one of these neighbors
has degree 4, by the same outer-square argument used in DEFECTS.md.
The other three have degree at most 3, so flipping those three already
improves by six. Both contradict the 682 upper bound. If d=2,
flipping y alone reaches 682, where each parity side has minimum
degree four and at most one degree-four vertex. Thus before flipping y
its four addable neighbors have degree at least four except possibly
one of degree three, for a sum at least 15. But the internal directions
among the four neighbors contribute exactly six to that sum, the two
retained directions at y contribute zero, and the two remaining
directions contribute at most eight. This bounds the sum by 14.

If |S|=680 there are four additions and one deletion. If the deletion
is the horizontal edge at x, the three horizontal additions at y
share no squares with it and must be individually addable. This is
impossible by the two-addition bound in DEFECTS.md. Otherwise there
are three additions at y and a single deletion there. Each addition
at y has at most one blocking square, hence its endpoint degrees
sum to at most eight. If d_S(y)>=5, all three new neighbors have
degree at most three, contradicting the at-most-one degree-three
vertex on that parity side. If d_S(y)=4, the three new neighbors
have degree at most four. At field sum 336 the polynomial in
DEFECTS-21.md sums to 32 on each side. A degree-three vertex
uses 24 of that budget; if one such vertex is present there is
room for at most one degree-four vertex (cost eight). Thus
all three neighbors must have degree four. Every added edge now
has one blocker, the only deletion at y. Any two such additions
at y lead to the contradictory two-outer-edge square in DEFECTS.md
(the other six squares each have exactly one radial edge).
The remaining case is d_S(y)=3. Flip y to get an odd-square
682-edge graph S' with degree five at y. Relative to S', the
candidate deletes two of the five now-retained edges at y and
adds back two of the three now-missing radials, with its off-star
addition unchanged. Both added radials need at least two blockers
since y has degree five, and can have at most two. The two-blocker
degree-sum bound nine forces both new neighbors to have degree
four, impossible for that side of a 682-edge graph.

If |S|=682, there are three additions and two deletions. Let a be
the direction of xy and e that of the unique horizontal edge at x.
An addition along a horizontal toggled edge at y can share a square
with a deletion only when the latter is one of the other three
toggles at y: the horizontal edge at x has a distinct direction.
If exactly one of the two deletions is at y, there are three additions
at y, including at least two horizontal. They would both need exactly
one blocker in S and so each would require degree four at both
endpoints. This contradicts the single degree-four vertex per parity
side. Zero deletions at y is impossible since there is just one
toggle elsewhere. If both deletions are at y, x's horizontal e edge
is an addition, and its only possible blocking square uses xy
(the vertical edge), which therefore is one of the deletions.
The one-blocker count yields d_S(x)=4. Also d_S(y)>=5, since two
adjacent degree-four vertices connected by a retained edge could
be flipped together for a net gain of two. The two horizontal
additions at y can therefore have no fewer than two blockers apiece:
one blocker forces both endpoints to have degree four. At most two
blockers are possible because there are two deletions. Two blockers
give an endpoint degree sum at most 9 (two blocking squares can
contribute two radials each and the other five at most one).
Consequently the two distinct added neighbors at y must both have
degree four. This is again impossible on one parity side.

The result excludes every defect count below 23. Nothing in this
argument excludes the remaining odd weights or decides whether
ex(Q8,C4) is 682 or 683.
