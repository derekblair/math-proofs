# Extra high donors in ordinary annular P1 blocks

Work under absence of 4-, 8-, 16-, 32- and 64-cycles in the original
simple cubic polyhedral projective map. Use the third core, its port
intervals and the previously validated A/B, P2--P9 and extremal-block
tariffs. The following extends the previous controlled extremal-block
class. Assume no P0, and every P1 component consists of exactly one
marked-corner block (of size two or three) with the same clean six-face
annulus as before. For each block require at least one of:
1. its number of exterior faces of degree at least eight equals its
   size, as in the preceding theorem;
2. its exterior ring is *ordinary*: every vertex of every exterior
   face is ordinary, except for the required single shared mark of
   the marked double-arc face at a size-two block.

There is no condition on the number of high neighbors in branch 2.
Blocks of both branches can coexist. This is still a restricted class,
not a proof for arbitrary rings or for the unrestricted conjecture.

## Selecting ordinary-ring donors

The six outside face slots are exactly the consecutive annulus slots
of the predecessor. A size-three block has alternating double and
single arcs. Each constituent P1 has one single-arc neighbor and two
double-arc neighbors. In branch 2, these are wholly ordinary and
their degrees are at least six (no P0, and the only quads carry marks).
For each constituent P1, if its single neighbor has degree at least
ten, take its full unit from that neighbor. Otherwise both its
double neighbors have degree at least eleven; take one half from
each. To verify the assertion, keep just the single and either
incident double and discard all other exterior paths. Test every
pair of degrees six through ten using the original interval of every
simple core cycle in that patch. The sole relaxed survivor is
(double,single)=(7,10), exactly a case covered by choosing the single.

For a size-two block, each constituent P1 sees four exterior faces:
both double-arc neighbors and its two single-arc neighbors. If one
single neighbor has degree at least eleven, take one unit from it.
Otherwise call a single neighbor eligible when it has degree ten,
call the ordinary double neighbor eligible at degree eleven or higher,
and call the marked double neighbor eligible at degree twelve or
higher. At least two of these four are eligible; take one half from
any two. If exactly one double were eligible and neither single
were, the other double and both singles would be in the finite low
ranges (marked double six through eleven, ordinary double and singles
six through nine). Keeping those three outside paths and omitting
the good one gives zero exact local survivors. If neither double
were eligible and at most one single were, keep all four exterior
paths of this constituent; the finite ranges are six through eleven
for the marked double, six through ten for the others, and at most
one single of degree ten. Again the local survivor set is empty.
The other constituent follows by symmetry.

The finite tests use the same compressed core cycles as the earlier
annulus packets. Deleting any untested exterior path only deletes
cycles. The entirely ordinary outside paths have no private route
increments. In all tested rings there is exactly the original
first-round mark of the block, so a core cycle of length l has
original lengths [l,l] or [l+1,l+2] according as it avoids or uses
that vertex. No assumptions are made about tree-like intersections
apart from the stipulated clean six-slot annulus.

## Joint capacities with the old blocks

Take the previous tariffs for all blocks in branch 1 and for all
A/B and P2--P9 recipients. Every P1 in a branch-2 block has no paid
neighbor outside its own P1 block: all its outside neighbors of
its actual map are wholly ordinary except the marked double at
size two. A wholly ordinary recipient cannot be any quad or
P2--P9 or P1, and cannot be P0 by hypothesis. The marked double
has just one mark but cannot be A/B or a pentagon (the former by
the exact 01 adjacency test, the latter because it would be an
additional P1 at the mark, contradicting size two). The branch-2
P1 cannot meet any P1 in a different block by the component
assumption. Its paid slots at a donor therefore form an isolated
run consisting only of a singleton or the double pair from the
same block. A donor sees a given block at only one annulus slot.
A singleton costs at most one, and a paid two-face pair costs at
most one total.

Below degree ten the new branch makes no payments. A degree-ten
payer of the new branch is ordinary, and pays only the new single
requests and A (all other tariffs require a marked endpoint or a
target with at most one ordinary vertex). The old extremal donors
have degree at least thirteen. All its paid recipient faces are
pairwise disjoint; A quads are independent, P1 from different
blocks are independent, and there is no contact between A and a
paid ordinary-ring P1. There are at most five of these attachments,
and at most three are A by the exact prior degree-ten bound.
Five would give a disk star with simple boundary, of length
10+2a+3(5-a) and five marks, where a<=3 is the number of A.
Its original interval contains 32 in each case, impossible.
Thus at most four recipients are paid, at cost at most one apiece,
as required for degree ten.

A degree-eleven new payer is ordinary. There are no old block
requests there. Only the A singletons and the new runs need paying,
all costing at most one per run and using at least two edge slots
including a gap. Thus at most floor(11/2)=5 is spent. At degree
twelve any marked-double payer (the only nonordinary new payer)
can handle prior baseline runs and new runs by the one-half
density bound: an old baseline run costs at most 1 or 3/2 for
one or two paid slots, and any new isolated run costs at most
one. Including one empty gap per run total cost is at most d/2.
The same bound applies to ordinary degree-twelve payers.

At degree thirteen, if an old block is paid the face is ordinary.
The new runs cannot merge with any old run and fit within the old
ordinary degree-thirteen run table. If only new blocks are paid,
use the isolated new runs and the baseline, giving <=d/2<=d-6.
At degree fourteen or more, the old run table already permits
isolated singletons and pairs of the new costs; their inability
to merge with any baseline run or old block run preserves the
earlier capacity proof. Thus all joint transfers fit.

Every P1 is now neutral. As before, first pay only clean A, use
an innermost nonfacial triangular disk to exclude contractible
nonfacial triangles (dirty boundary members cannot receive the
unit clean-A payments), and then pay all A by essential-chord
selection. In applying the disk argument note that our full-unit
payments to P1 may leave the interior. Such an edge can point to
a DIRTY P1 in this theorem, so the previous universal half-edge
loss bound does not by itself apply. To get strict positivity,
observe that a full unit is sent only to a P1 from its ordinary
single-arc neighbor. A boundary triangle would need *every*
boundary-to-interior edge to be a full-unit payment to attain
zero interior charge. Then all boundary endpoints with interior
neighbors would be P1. Each boundary vertex has an interior
neighbor (it is the third-vertex property of a nonfacial
triangular disk), hence all three boundary vertices are P1.
An ordinary-ring P1 can have no P1 neighbor outside its own
block; thus any such three P1s belong to its own marked block
of size three, whose dual triangle is facial at their common
marked primal vertex. This is incompatible with a nonfacial
boundary triangle. If some boundary endpoint is not P1, its
positive interior edge receives at most a half unit, because
it cannot be a clean A. Therefore interior final sum is strictly
positive and the same essentiality bootstrap goes through.
Old-extremal P1 receive only half units, so do not change this
equality argument. Finally all charges are nonpositive, contrary
to Euler total +6.

## Literal open-port controls

The exact cycle enumerator also builds two literal original
open-port patches with more high neighbors than the block size:
size two exterior degrees (8,15,15,7,15,15) and size three
degrees (6,18,18,18,18,18), in cyclic slot order starting at a
double arc. Neither has a simple cycle of length 4, 8, 16, 32
or 64. In particular extra high neighbors do not imply that all
double donors meet the earlier extremal degree thresholds.
Both controls are open-port patches, not closed cubic projective
counterexamples. They illustrate why the new donor selection
is needed.

Run sh replay.sh and compare stdout to EXACT.log.
