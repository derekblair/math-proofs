# Projective max-nine: an arbitrary octagon block with nonagon endpoints

Additive extension of the any-quota heptagon-dominated theorem
(archive SHA256
9010bb3c3072230b7750d956e4fb39382840c600961f03d40c0b45d64abe8c95)
and its arbitrary all-octagon block variant (archive SHA256
5e318a801e47bc70aeb0671af6392494918d4c25ed45dcc5922228f23f73a5d6).

Let the finite simple connected cubic core be polyhedrally and
cellularly embedded in the projective plane with all faces 5–9.
After arbitrary partial triangle truncation it has an 8-, 16-
or 32-cycle if each nonagon independently meets any of:

1. At most two neighboring faces have size at least seven.
2. At most one neighboring face of size at least seven is
   not a heptagon (there is no cap on the heptagon count).
3. It has at least one heptagon neighbor, and its nonheptagonal
   larger neighbors form a single consecutive block in its
   cyclic link. All interior positions of that block are
   octagons; either or both end positions can be octagons
   or nonagons. The block can have any length.

Empty or one-seat blocks were already included under option 2.
No full max-nine theorem or Lean verification is claimed.

## Colors and nonagon contacts

The unconditional preceding palette reductions P4/P5/H3/B2
and N8/N9 are assumed. The low smaller types are P0/P1/H0,
high H4; low B0 and high B3/B4. Opposite-color edges among
these types are forbidden. Deleting the entire exception
block in option 3 leaves a continuous path of smaller faces
and heptagons, including at least one heptagon. Thus they
all agree in color, and this defines the homogeneous
nonagon color also when there are no smaller seats. This
keeps all mixed nonagons in option 1. Their nonagon partners
if any are mixed too, because the actual smaller flanks of
a mixed N's two larger edges witness both colors at the
other endpoint. The at-most-two mixed-component closure
uses its quota only at such mixed Ns and hence still holds.

Afterwards, any N–N edge whose actual flanks include a smaller
face has equal colors at both endpoints because that smaller
face is shared. If no flank is smaller, both endpoints have
at least three larger neighbors. From either endpoint with
option 2, the two flanks would be Bs. From a new option-3
endpoint, its partner N occupies an end seat of its block,
so the outside flank at that end is a B or smaller; by
assumption it is a B. Every B neighbor of either endpoint
agrees with that N's color by the homogeneous link path
(the option-2 case also has one homogeneous smaller/B
path from deleting its exceptional seat). This common B
again forces N–N color equality. The N–B colors agree by
these same local path arguments, or a shared smaller flank
when the N has quota two.

## Low N3 with all neighbors larger

At a newly allowed low N there is at least one B0 neighbor,
so N1/N2 cannot occur. If smaller seats are present, N3 is
impossible because its only smaller neighbor type is H4.
For low N3 with no smaller neighbors, any of its three
marked corners must lie between two exceptional block
seats: each B0 incident edge has zero marks, the block is
contiguous, and B0 occupies the complement. Thus if the
exception block has k seats, mark positions are 1 through
k−1, with 4≤k≤8 now necessary.

If either end of the block is an octagon, begin at that
end. The O touches the B0 outside the block, so is O1.
The earlier N3/O1/B0 fan enumerates every 3-subset of
the k−1 permitted mark positions on the known central
nonagon circumference, every other permitted O1 mark,
and all possible internal octagon labels. Its exact
replay is strengthened here to assert that no extension
configurations reach the final exceptional seat: the
maximum zero-based prefix position queried is less
than k−1. Consequently replacing the far-end O1 by
a nonagon does not affect any explored input constraint,
and cannot revive a survivor. It does not assume any
type constraint on future unselected faces; every prefix
uses only selected face types and fixed N3 center marks.

When both ends are nonagons, anchor at the actual
central N3/B0/end-N triangle. This end-N is low by
N–N color agreement (which was proved without excluding
N3), and shares the B0; consequently it is N0 or N3
by pair palette. The other eventual end also is N0
or N3; the code allows both and never needs to reach
it. The chosen initial three-face patch is unique given
its face sizes and the prescribed actual corner. Its
two shared edges at each face are consecutive there
and the leftover gap has length face-size minus two.
Index central N3 perimeter from position 0 at this
actual corner, then position 1 along the shared edge
with the end-N. The next positions follow the central
face along the exceptional block, so the permitted
mark locations are exactly 1 through k−1. Each of
the 70 subsets across block sizes 4..8 is considered.
If the end-N has m marks and position 1 is marked,
already one of its m marks is prescribed (so m=0
is infeasible); otherwise every permitted end-N mark
is on its perimeter away from the center and
the unmarked B0. There is no hidden assumption on
other external labels.

Continue into the consecutive O block with arbitrary
O1/O2/O3 faces. All optional shared old-face edges,
cyclic edge orders, positive remaining gaps, genuine
zero shared-corner gaps, and compatible marks are
replayed by the same selected fan construction from
the antecedent. A next prescribed face is always
distinct from previously selected faces because
different slots in the simple nonagon link are
different graph vertices. If a previous face occupied
that next pivot corner it would be impossible to add
the intended distinct face at a cubic vertex; such a
row is discarded. A single repeated ending B0, if
its run has length one, need not be added as a new
face. No branch reaches that point. For every k from
4 to 8 the exact checker excludes all marked patches
after the first two O additions, well before the
final endpoint enters the search.

Thus low N3 is excluded in all newly allowed cases.

## Completion

All low nonagons are N0: other marked types were
eliminated above or by the preceding at-most-two
proof. No low N–N edge remains, because colors agree
and N0–N0 would have the unmarked 16-cycle perimeter.
Consequently a low newly allowed option-3 N has no
nonagon at either end of its exception block after
all. Its entire block consists of octagons. The
preceding all-octagon block proof excludes every
such low N from larger contacts. The high-N proxy
logical finish and isolated-low-nonagon finish
are unchanged, giving the required 8/16/32 conclusion.
