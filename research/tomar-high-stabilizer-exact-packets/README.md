# Exact exclusion of the maximal-stabilizer Tomar pencil packet orbit

In the nonconcentrated four-plane pencil profile, take the unordered
packet partition represented by masks (22070433,69802250,42345044),
in the prior K333 edge order. The zero stabilizer has order 108.
It gives **924** chart orbits, representing 373,248 internally
normalized literal placements at the fixed packet labels. All these
charts have full pre-singleton projected tangent support in every
orientation. Nevertheless this entire packet orbit is excluded by
exact one-zero and concrete matched-line constraints.

Among the 924 chart representatives, 699 have no valid affine
one-zero extension. The other 225 yield 544 normalized exteriors.
For every one of those exteriors, the single oriented line (0,1)
already excludes every pair of the 72 choices in the other two planes:

| First rejection reason | Normalized exteriors |
|---|---:|
| Missing exterior tangent | 400 |
| One interior side has no viable tangent support | 106 |
| Neither support test fails, but no exact resolution | 38 |
| Individual matched-line survivors | 0 |

The normalized count is over chart representatives and singleton
gauge. It is not the number of raw ambient designs. No claim is
made about other packet orbits, compatibility of complete
resolutions, or an order-12 plane outside this specific profile.

## The new interior-state support check

The published matched-row lift gives all geometric rows over the
union of possible interiors on the two other planes R and S. A
full orthogonal resolution uses all 81 tangent identities for its
fixed interior pair: 63 exterior identities and nine internal
tangents on each side. For each viable geometric row record both
specific internal line identities, identified by contact plus
its three distinct outside points. For any proposed R interior
state, all nine of its own required tangents must be present in
this union, and the same holds on S. This tests support even
before committing to the other side. If all 72 states on one
side have a missing tangent, no pair can work.

The converse is not true: a state's supported tangents could
require different choices on the other side or be unable to
coexist in a simultaneous cover. Therefore surviving states
are still subject to the prior exact match on all 81 identities.
The abstract no-support implication is checked in ordinary Lean.

## Independent finite checks

1. The complete chart orbit list is constructed by explicitly
   applying each zero stabilizer permutation together with each
   compatible plane permutation, including the induced grid side
   swaps. No unchecked Burnside count is used to find representatives.
   The count matches the published census. The grid set for each
   packet is independently checked by partitions into matching
   triples and by direct nine-cell placements.
2. The affine enumeration visits all eight sign systems and
   every allowed free-coordinate assignment. An independent
   literal Latin-table exact cover checks the sign counts of
   every chart, including empty charts. Every emitted exterior
   has exact 780 distinct point-pair coverage in the full
   chart with one choice of interiors. Different choices in a
   fixed plane realize its same point-pair footprint.
3. The geometric union is generated first by the prior
   seven-exterior-row lift, and independently by an Algorithm X
   traversal of 38 exact-cover columns: 27 outside points, nine
   prescribed contact roles, one R-internal role and one
   S-internal role. For the latter search, all eligible interior
   lines are independently generated from one point in each of
   the three required groups, not from the 72-option lookup. Each
   occurs in some interior by the orthogonal Latin model.
   Both methods agree on geometric row counts and specific exterior
   and inside support sets wherever the inside gate is needed.
   The `--independent-absent` replay also checks the exact exterior
   support vector for every initial exterior-support failure.
4. For every residual exact-cover rejection, the primary method
   distributes lifted rows to option pairs and exact-covers the
   81 indexed tangent blocks. The independent method instead
   individually filters its independently generated geometric rows
   through each pair of concrete interior line maps, translates
   the result into 81-bit integers, and runs a memoized exhaustive
   union-cover backtracking algorithm. It agrees on rejection,
   with no cutoff or solver-status inference. The PG positive
   control has 1,296 geometric rows and three accepted pairs.

As an additional diagnostic, the first emitted exterior of
literal chart ordinal 0/sign 0 passes full **concrete exterior**
support in all 12 orientations. For each orientation it still
has zero accepted interior option pairs, independently checked
over all 5,184. The diagnostic log gives the number of geometric
rows and the two sizes of the surviving inside-support domains.
This separates even the all-12 exterior-support test from the
needed orthogonal resolution condition.

## Follow-on: two exact complete packet orbits

See [FOLLOWON.md](FOLLOWON.md).

## Replay

Run `./replay.sh` with Node.js and Lean 4.27 (set `LEAN` as needed).
It reconstructs the complete frontier logs in a temporary directory and checks
their literal hashes against the frozen originals. The paired replay modes
must separately reproduce those hashes. The published diagnostics and Lean
logs are checked line by line. Neither the finite global replay nor the packet
exclusion is a complete theorem elaborated in Lean.

References: [earlier pencil census and binary gates, PR #165](https://github.com/derekblair/math-proofs/pull/165)
and [Tomar's arc and orthogonal-resolution axioms](https://hexagonmath.org/pdf/2611.00389v1).
