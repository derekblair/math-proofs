# Pre-census restrictions for the P21 sole-unmarked multi-loss remainder

Use the isolated 14/14 order-62 frame and the notation of
[the multi-loss proof](../multi-loss/PROOF.md): P=21, total old-stock
loss Δ≥2, and c=1 exactly when Cp exists and its nonlone target is
old. The 49 exterior vertices and occupancy bound force I=104,
seventeen exact large triples, and degree twelve at every owner.
Physical two-owner support always means true D **or Cp**, not just D.
These restrictions do not close the P21 chamber.

## Cuts on the three-ghost support graph

If the unmarked owner h is old, the previous bound leaves Δ=2 and
ghost incidence sum H=16+c. All three ghosts are marked. Suppose
their support graph is a two-edge path. Only its two nonadjacent
endpoints can share an old contact. Its middle vertex is already one
common marked neighbor of those endpoints, so their marked K2,3
bound leaves at most one common marked old. The eight marked olds
contribute at most nine contacts; h contributes at most three, and
the internal path contributes four incidences. Hence H≤16, impossible
if c=1. At equality c=0, h meets all three ghosts. Its augmented
edge to the middle ghost then has both endpoints of the path as
common marked neighbors, contradicting the existing mixed-edge
book bound. This uses the previously audited promoted-support
version of that bound, also when Cp has a ghost target. A
three-edge marked ghost triangle is already prohibited. Thus at
most one ghost edge is possible in the old-unmarked remainder.

If h is a ghost, the three-ghost support triangle is impossible.
Each of the two h/marked-ghost pairs already has the other marked
ghost as a common marked neighbor, so their mixed book bounds
permit no shared old. The pair of adjacent marked ghosts also
cannot share an old by the marked triangle rule. The three old
contact sets are disjoint. Consequently H≤9+6=15, whereas the
P21 stock identity gives H=15−c+Δ≥16.

## Exact triple restrictions at saturated olds, assuming no BASE

For a saturated old u, let m(u) be the number of other old
owners at distance at least three in the old chart, including
disconnected ones. Let S(u) consist of these olds and the three
ghosts. Any owner in S(u) without a physical two-owner support to u
is separated, and needs a blocking edge by
[the full-owner extension argument](../i103-prune/I103-BLOCKERS.md).
This remains valid with a Cp column elsewhere: exclude that physical
pair in the definition of separation. At a saturated old Cp target
the Cp has a prescribed zero far mask. Use the physical pair exclusion
for the candidate x, so that Cp causes no additional hit in the clean
extension. An old root of degree at least three cannot have this
zero mask in the marked-eight atlas.

For root degree d=3 or 4, use the non-BASE blocker capacities
one and zero, respectively. They are the same triple capacities
as in the I103 proof. Thus u must have at least m(u)+d−1
physical two-owner contacts inside S(u). A saturated marked old
of chart degree four must have m=0 and all three ghost contacts.
At degree three it has m≤1, and when m=1 all three contacts
must lie in S(u). The d≥3 clause above excludes an extra Cp
target contact. For an old-unmarked source with s ghost edges,
write a,b for the numbers of saturated **marked** degree-four
and degree-three olds. Sum the common marked old counts of the
three ghost pairs: each degree-four old contributes three and
each degree-three old at least one. Adjacent pairs have no common
marked old and each other pair has at most two. Therefore
(3a+b≤6−2s).

There is a stronger pair restriction: two saturated old roots
of degree at least three at old-chart distance at least three
must have a physical two-owner column. Otherwise they are
separated. Any ordinary triple incident to both would need a
nonempty far mask at both, so its third owner would be a
common chart neighbor. There is no such triple and hence no
required blocker. This argument also works in the nearby I104
one-quadruple chamber: at most one shared large column remains,
not enough for a blocking edge.

At degree two the non-BASE cap is three, attained only at kind-5
roots 3 and 4. This follows by enumerating the exact blocker
b-matching on the five far positions with capacity 2 minus
mask size. With three separated misses the unique zero far
slot has to carry two misses and the four lights one each.
The two atlas rows admit only the following saturated edge
multisets, using their actual position indices:

    kind 5, root 3: (1,4), (2,5), (4,7)
    kind 5, root 4: (0,3), (2,5), (3,6)

A saturated Cp target uses its zero slot for the physical
two-owner column and cannot achieve this three-miss pattern.
No receiver charge is claimed here for either low position;
the existing competition gate would still apply.
