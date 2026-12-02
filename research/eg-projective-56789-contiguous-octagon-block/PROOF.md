# Projective max-nine: an arbitrary contiguous octagon block

This is an additive widening of the any-quota heptagon-dominated
theorem (packet SHA256
9010bb3c3072230b7750d956e4fb39382840c600961f03d40c0b45d64abe8c95).
In the same finite simple connected projective polyhedral cubic-core
setting, with facial sizes 5–9, every arbitrary partial triangle
truncation has an 8-, 16- or 32-cycle if, independently at each
nonagon, at least one of the following holds:

1. At most two neighbors have size at least seven.
2. At most one neighbor of size at least seven is not a heptagon.
3. It has a heptagon neighbor and all nonheptagonal neighbors of
   size at least seven are octagons in one consecutive block
   in its cyclic link.

There is no imposed length limit on the block in option (3).
No general projective maximum-nine or Lean result is asserted.

Use the prior unconditional marked palette excluding P4/P5/H3/B2
and N8/N9, and the prior definition of low smaller faces P0/P1/H0,
high H4, low heptagon B0, high heptagons B3/B4. None of the
oppositely colored faces from these lists can meet. At a new
option-(3) nonagon, remove the entire contiguous octagon block.
The remainder is a continuous link path of Bs and smaller
neighbors, all agreeing in color, including when there are
no smaller seats (the path contains a B). Thus every mixed N
still obeys option (1). Every N neighbor of a mixed N must
also be mixed, by the two actual smaller flanks of their
shared edge, one per color. The exact quota-two mixed arguments
are unaffected by the extra homogeneous faces and eliminate
all mixed Ns. On an N–N edge either at least one actual common
flank is smaller, or both ends have at least three larger
neighbors and are necessarily option-(2) (since option (3)
excludes N contacts). In the latter case both common flanks
are Bs. Hence N–N color agreement remains valid. Every new
option-(3) N also agrees with its adjacent Bs by the link
path.

Assume no target. For a low newly allowed N, its B neighbors
are B0 and the smaller neighbors, if any, are P0/P1/H0. Types
N1/N2 cannot touch B0, and if it has any smaller neighbors N3
is also excluded by its smaller-neighbor palette (only H4).
The only new possibilities are unmarked N0, or N3 with all
neighbors larger. Blocks of length at most one are already
handled by the preceding theorem, as are all quota-two cases.

## N0 low with an octagon block

If an N0 touches an octagon it is O2 or O3 by the pair palette.
Neither O2 nor O3 may touch B0. Thus both external flanks of each
B0 run are smaller, and a B0 run cannot be singleton (the prior
N0/B0/P0/P0 unmarked perimeter-16 diamond would apply). The sides
of every B0 run are distinct P0 (H0 or P1 at an actual flank gives
a 16 lift on the N0/B0/smaller actual triangular patch). If six
B0s are consecutive, the earlier fan excludes them. Otherwise
each B0 run has length two through five. Every smaller run is
adjacent to a B0 run on at least one end, because there is only
one contiguous octagon block. Therefore every smaller run is
singleton P0: a longer run and its adjacent B0 run would have
a forbidden fan P0–B0^r–P0–(H0/P1). In particular outside each
end of the octagon block is a P0, and the end octagon itself is
O2 (O3 cannot meet P0). The next two seats beyond either of
these P0s, away from the octagon block, are B0 by minimal B
run length.

For a two-octagon block enumerate the prescribed six rim seats
P0,O2,O2,P0,B0,B0. For block size at least three, the shorter
prefix P0,O2,Oz,Ow suffices, with z,w independently 2 or 3
(test all four choices, even if a final block end would force
O2). In all cases start with the known actual N0/P0/O2
facet, whose only input marks are the two O2 marks outside
the unmarked N0/P0. Extend along the given rim as in the
prior fan proof; the next neighbor is the third face at the
far end of N0–last. All optional contacts, edge orders,
positive gaps and exact marks are replayed. Each slot is
distinct in the simple N0 link; the checker discards any
generation where another old face already occupies the
new requisite corner (then the intended distinct new face
would be a fourth at a cubic vertex).
For the two-block sequence the exact stage ledger is
320/80, 136/52, 364/16, 112/0 (tested/surviving).
For the length-three prefixes the final counts are
11,490, 5,696, 14,300 and 7,144, all with zero survivors.
This is independent of the total number of remaining B0s
and does not assume any of the optional rim contacts absent.

## Low N3 with no smaller seats

When all neighbors are larger and the one octagon block
has size k, there is a B0 run on its complement of length
9−k≥1. The only places to mark on the N3 perimeter are the
k−1 corners internal to that octagon block, since every
corner on a B0 contact is unmarked. Therefore k≥4, with
k≤8 because of the B0. The two end octagons are O1,
since they touch B0 at their actual corner, and no other
octagon type in the palette can meet B0.

Start from the actual N3/O1/B0 triangle at one end of
the block. The primal N3 boundary has nine known vertices.
Label its vertex 0 by that actual triangle corner, and
travel first along the N3–O1 shared edge to vertex 1,
then continue around N3 to vertex 8. This indexing does
not assume an orientation of the ambient surface; it
only chooses one direction around this facial circle.
Mark every 3-subset of positions 1 through k−1, a total
of 70 possible center masks over k=4,5,6,7,8. The one
O1 mark is already present if position 1 is marked;
otherwise it is any of its perimeter vertices outside
N3 and B0 (both contacts' known positions are then
unmarked). The then-needed successive octagon seats
can have any of O1/O2/O3 (final O1), and every compatible
shared-edge and mark placement is chosen. Apply exact
pair perimeters and all simple patch cycles after each
step. Fixed center marks at every new seat are already
accounted for because they lie on the entire known
facial N3 perimeter from the initial patch. If reaching
the other block end with just one B0 globally, the
final shared corner must also contain the first B0
already selected; otherwise an additional B0 is
prescribed. The exact checker in fact dies at or before
the fourth O seat for every k, so those possible end
cases are never needed. The ledger is recorded in
REPLAY.log.

All new option-(3) low nonagons with a nontrivial
octagon block are therefore excluded. The remaining
low N have no larger neighbors by the antecedent, and
its high N proxy localization and isolated-N closure
apply unchanged. No new high-to-low complementary
contact was introduced: smaller and B color agreement
and N–N color agreement were established above.
