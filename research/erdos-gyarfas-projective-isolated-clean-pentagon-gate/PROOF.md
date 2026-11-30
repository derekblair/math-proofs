# Paying isolated clean P1 pentagons, with a literal local tariff obstruction

Assume the original cubic polyhedral projective graph has no simple
4-, 8-, 16-, 32- or 64-cycle. Work in the third core and use the
previously checked port palette, A/B quad payment bounds, and the
simultaneous discharging of pentagon types P2--P9. Write 0 for
ordinary, 1 for a first-round mark, and 2/3 and 4/5 for short/long
supermark and third-mark port routes. The remaining P1 is 00001.
This packet excludes the subclass in which P0 is absent and every
P1 is clean and is an isolated vertex of the dual P1 subgraph.
It does not exclude P1 components of positive size greater than one
or those containing dirty P1.

## Two selected donors per clean isolated P1

Index the P1 boundary 0,0,0,0,1 cyclically. The eligible recipient
edges are the two 01 edges and the two outer 00 edges; exclude the
middle edge in the run of three 00 edges. Call an adjacent donor
acceptable if it has degree at least ten, or degree nine with tag
different from 000111113, or degree eight with tag 00000001 or
00000011. Pay one half from each of any two acceptable donors
on those four eligible edges.

Such two donors always exist under the hypotheses. If they did not,
at least three of the four edges would meet unacceptable neighbors.
None of those could have degree five, by P1 isolation and the exact
pentagon adjacency table. They would have degree four, six, seven,
or one of the specified excluded tags of degrees eight and nine.
The checker enumerates each of the four choices of three edges,
every candidate tag multiset at the three edges using port endpoints
and the simple two-face union, and each compatible outer shoulder
route for consecutive selected neighbors. Test every simple boundary
of the center plus a subset of these neighbors (and the checked
two-neighbor union at each shoulder). These boundaries are simple
because the center is clean, so nonconsecutive neighbors are
disjoint and contiguous blocks attach along one disk-boundary arc.
The overlapped shoulder compositions and central vertex incidences
determine the counts exactly. There are zero survivors in each
of the four three-edge choices.

## Joint donor capacities

Add these 1/2 requests to the existing A/B/P2--P9 tariff.
At degrees at most seven this changes nothing. The previous
normal-group, P5, and special-supermark overcounts still apply,
and add the independent maximum of the possible P1 attachments
at the SAME donor face tag. P1 recipients are mutually disjoint
by isolation, so all subsets of just these recipients must pass
the exact disk-star interval tests. The joint overcount leaves
only eleven potentially over-budget donor tags of degree 8--11.
The cyclic search with direct neighbor-pair restrictions, remaining
sector compatibility and tests on all mutually nonadjacent selected
subsets resolves ten. Its one remaining overcount is 00000001.
The check also requires that an eligible P1 attachment cannot
have a paid companion on both cyclic sides.

The degree-eight face F=00000001 can donate only to A and P1,
by its exact two-face recipient checks. At most one A can be
attached: if two attach, the disk union has length twelve and
at least two marks unless both exposed edges are 01, giving
16. Both cannot use 01 because the donor has only one mark
and the A faces are vertex-disjoint. If an A and a P1 attached
to F are disjoint, their three-face union has length thirteen
and at least two and at most three marks (at most one of their
disjoint attachment edges can contain F's only mark). This
gives 16. Thus when one A is attached, every attached P1 must
meet that A. But a P1 can only touch A across 00, and the two
00 edges on A are consecutive; mutually disjoint P1 cannot
occupy both. The cost is at most 1+1/2. With no A, at most
four disjoint P1 attach, costing at most two. So F can pay.

For d>=12, around a donor, consider a run of consecutive paid
neighbors. A P1 may meet only A among paid targets, always
across 00, and each of our eligible recipient edges on P1 is
consecutive to at most one other 00. Thus P1 has at most one
paid neighbor in the run. A can meet a P1 across 00 and P2 or
P5 across 01, but each edge of A is consecutive to exactly
one edge of each of those types. All other paid targets
continue to have at most one paid neighbor in the run, as
in the P2--P9 proof. Consequently a run has at most three
members; a three-member one is P1,A,P2/P5, costing at most two.
Each run occupies its face slots and at least one following
empty slot. Singleton cost is at most one, pair cost at most
3/2, and triple cost at most two, giving total <=d/2<=d-6.

The total tariff therefore makes every clean face nonpositive
and all P1 neutral, while still exempting dirty A initially.
An innermost contractible nonfacial dual triangle would have
only clean interior vertices and their raw charge sum would
equal the positive number B0 of boundary-to-interior edges.
Its boundary vertices are dirty, so none receives the unit
payment to clean A. All other transfers cost at most one half
per edge, so interior final charge would be at least B0/2>0,
a contradiction. Thus all nonfacial triangles are essential
and the extra-chord lemma supplies two donors for every dirty
A. Pay them by the same capacity-checked tariff. Every final
charge is nonpositive, contradicting projective Euler total +6.

## Why the donor selector is needed

A literal counterpatch to simply charging arbitrary high donors
is provided by obstruction.py. In the third core take an octagon
F with cyclic tags 00131013. Attach A quads on its edges (1,2)
and (5,6), and P1 on (4,5), with the last two faces also sharing
an ordinary edge out of vertex 5. Expand the three first-round
marks and the two long supermarks to their original gadgets.
The resulting 32-vertex subcubic patch has eight open ports
and no original 4-, 8-, 16-, 32- or 64-cycle, by literal
enumeration of every simple cycle. But the donor F would
receive two unit A requests and one half-unit P1 request,
above its degree-eight budget of two. It is not an asserted
closed cubic projective map. The donor selector excludes this
tag for P1 payments and is what makes the local budget work.

## Marked-corner blocks beyond the solved subclass

In any map, P1 faces meeting along 01 have the same unique
mark. At a marked vertex there are exactly three incident
faces, so a connected block of such adjacencies is exactly
one clique on one, two, or three P1 faces all sharing a
single mark. A two-face block has simple boundary interval
[9,10] (eight core edges and one mark); a three-face block
at the marked corner has simple boundary of nine entirely
ordinary edges. A three-face block has no outside donor at
that marked corner at all. This is the next obstruction to
extending the isolated-P1 recipient rule: one must source
payment collectively along other block boundary edges.

Run sh replay.sh and compare stdout to EXACT.log. The
arithmetic/type and literal cycle checks use ordinary Python
with assertions enabled.
