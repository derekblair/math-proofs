# All robust six-mark caterpillars admit a zero-load coloring

**Scope.** A physical cubic tree has labeled leaves at exactly six
marks, and its internal vertices induce a path. In the quotient identifying
leaves with the same mark, assume all cuts separating marks have size
at least four. Then there is a proper nonzero Klein-four edge coloring
whose total load is zero at each mark. There is no length assumption.
The result closes the two-mixed-cherry row of the six-mark obstruction
kernel. It does not solve robust six-mark trees of general shape.

We use the previously verified robust five-mark theorem. If a rooted
literal twig has a profile invariant under the two independent
translations which add either of two independent nonzero hues at both marks a,b,
then translate by the appropriate combination to restore those two
loads after first merging a,b. Every valid cut in the merged instance
is an original marked cut, so robustness survives. A flow in the
merged instance gives original total loads at a,b equal; moving their
common value within the literal twig repairs both and preserves its
actual stem hue and all other loads. Labels outside its support can
never participate in such a period. This is the standard pair-period
repair, not an assumption that all trees have a pair period.

An endpoint monochromatic cherry can be replaced by a single leaf at
that mark. Its exact end color load is its stem color by conservation;
for a binary cut the fixed pinned cost including its stem is zero if
the pin agrees with the mark and one otherwise. Thus suppression and
later extension preserve cuts and flow. Repeat until the two cherries
are mixed. Robustness ensures at least four leaves at each mark, so
the internal path cannot disappear during suppression. Below we use
six labels and both end cherries mixed.

## Exact states, all lengths

For a rooted half of the path normalize its stem to A=1. A load
vector has total XOR A, so five coordinates (a 1024-point bitmap)
determine the sixth. The exact profile at the initial cherry is
the set of its two possible proper edge orders. When appending a
fork with a monochromatic twig on mark i, choose the old branch's
stem B or C; the other hue is contributed by the new twig.
For both choices, apply the corresponding global palette permutation
to each old load vector, then XOR the monochromatic contribution
at i. This yields the exact new bitmap. Each individual map injects
the old set, so its width cannot decrease.

The cut state records 64 costs, one for each side assignment M
of the marker labels, fixing the point outside the incoming stem
at side 0. Entries are clipped at four. The side-1 outside cost
is obtained by complementing M. At a fork with new mono label i
and b=[i∈M], the update is
   c_new(M) = min(4, c_old(M)+b, 1+c_old(M^63)+(1-b)).
It minimizes over the two actual fork sides, paying its stem if
needed. Pole clipping commutes with addition of nonnegative costs
and minimization at threshold four. At an edge between two rooted
halves, the exact cut (clipped at four) is the smaller sum from
pinning both halves' outside point to one common side: use a
degree-two subdivision marker between them and freely optimize
its side. Thus for each singleton marker cut a necessary condition
for robustness is that both outside-pin sums are at least four.
Despite tracking the entire cap state, the final census needs
only these twelve singleton conditions to ensure color contact.

Generate the joint profile/cap state from a cherry, then apply
every one of the six possible marks until no new canonical state
appears. The mark renaming permutation acts jointly on the entire
profile and cuts. Canonicalization sorts labels by three scalar
load counts and their two singleton caps, and minimizes over all
permutations in the resulting equal-signature blocks. This
picks one representative from each label orbit. Explore only
width at most 512, discarding identified pair periods. Monotone
width means every rooted half of eventual width at most 512
has had width at most 512 throughout its construction. In a
hypothetical no-flow tree no actual rooted half can have a
pair period by the repair above. Hence this finite closure
covers its halves of every physical length, including revisits
and cycles, without any assumption about half depth.
It saturates at 206,628 joint states. An independently implemented
coordinate/palette checker confirms the initial state and every
required transition (320,705 successors verified, 703,284 above
the permitted width, 215,779 periodic among those at most 512).

## Width separator: balanced edge or one graft

At any edge, normalize both stem hues to A. Profiles contact
exactly when a proper coloring balances every mark: each side
then gives the same six loads, and equal components cancel in
Klein four. In any hypothetical no-flow tree, the widths thus
sum to at most 1024 at each edge. Move from the left cherry
towards the right cherry. The left width never decreases;
the right width never increases. At the first edge the left
width is 2, and at the last edge the right width is 2.
If an edge has both widths at most 512 it is in the balanced
case. Otherwise the left width first exceeds 512 at some
point; its preceding edge has left width at most 512 and
right width greater than 512. At the next edge the left
width is greater than 512 and the right width is at most
512 by the disjoint sum bound. Both edges meet at a literal
shaft fork. Consider the left half before that fork and
the right half after it; these are both in the joint closure.
Graft one physical mono leaf at the center mark onto the left
half. Its width exceeds 512; the right half still has width
at least two, so the graft has width at most 1022 in a
no-flow tree. Thus it suffices to check a grafted left state
of width 513..1022 and a small right state, over all six marks
for the graft. There are 478,508 distinct eligible grafted
states, and these are separately generated by the independent
checker through its own append and label normalization code.
The census need not assume a lower bound on either ungrafted
half or require that the opposing graft also has width >512.

## Exhaustive joins

Group joint states by the twelve singleton pinned costs, with
their six retained label positions. Pair the left and right
groups by all relative label permutations (720), skipping
a permutation with a singleton sum below four. In the balanced
edge case the two group roles are symmetric and we need no
reversed repeat. Any permutation whose mapped label positions
satisfy the costs is included; there is no exclusion for
proper support or absence of a common edge. Both modes may
skip pairs with width sum over 1024 because they already meet.

For each remaining group placement, first intersect the records
common to every profile in either group. A common record here
certifies the whole family of pairs. For the rest, index the
right profiles by each of the 1024 load coordinates with bit
vectors, query each left profile in its relative frame, and
remove right indices with any common literal record. This
computes the exact complement of the matching right profiles.
In the balanced-edge mode there are 33,657,640 group placements;
33,221,796 end at the group intersection and the remaining uses
598,656,301 exact row queries (including immediate common-record
tests). In the overwide-graft mode the corresponding totals
are 85,130,084, 83,746,478, 260,873,742. **No disjoint pair passes
even the singleton gates**, so no additional cut threshold is
used in the measured exclusion. This includes the entire
previously separate proper-support/proper-support corner.

The written graph reduction and the completed finite closure
and join census prove the stated path family, using the five-mark
predecessor for period repair. The normal Lean file checks width
arithmetic, palette identities and local clipped cut arithmetic;
it is not an end-to-end elaboration of the C++ census or graph
proof. No unbounded-length word enumeration is used.

## Replay

Use a little-endian C++20 compiler and ordinary Lean 4.27:
`LEAN=/path/to/lean bash replay.sh`. Temporary closure and
independent-graft files are regenerated, not shipped. Binary
serialization is checked for 192-byte records and little
endianness; the deterministically sorted closure's SHA256 is
pinned. The optional independent pair method uses per-group
profile inclusion-antichains and ordinary bitmap intersections
rather than the primary inverted coordinate index.
