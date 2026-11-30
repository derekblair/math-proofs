# Two complete literal packet partitions fail the Tomar matched-line gate

All literal placements of these two fixed ordered packet partitions
have now been exhausted (masks in the pinned K333 edge order):

* (276122,16976229,116965376): 8 placements, each with 256
  normalized one-zero exteriors, hence 2,048 exterior cases.
  Each has a missing exterior tangent at orientation (0,1);
  the missing-support range is 1–17 out of 63.
* (287635,3343468,130586624): 16 placements, eight with no
  normalized one-zero extension and eight with two each.
  All 16 exterior cases have a missing tangent at (0,1);
  the missing-support range is 5–19 out of 63.

No pair fallback is required for these 2,064 cases. This is a
conditional exclusion within the four-plane pencil profile and
these two **packet partitions**, not a census of all packet
partitions or an existence claim for any outside geometry.

## Direct gate immediately after the affine emitter

Use the matched-row theorem from the [pinned affine and incidence
lane](https://github.com/derekblair/math-proofs/pull/165): a valid
transversal at a prescribed orientation (P,Q) takes exactly
one R-interior tangent and one S-interior tangent. After choosing
their two contacts and seven disjoint exterior tangents at the
other contacts, the six-point remainder can lift only if there
is one point in each of the four exclusive classes
(singleton R, QR, singleton S, QS) and two points in the shared
class RS. For the union over all 72 interior choices per plane,
the pattern condition is also sufficient: every prescribed
concrete R tangent occurs in some R-interior transversal design,
and likewise S.

To see this independent of the lookup tables, consider the
orthogonal Latin pair over F3 with output coordinates
x+y+u and x+2y+v. Each output is Latin (each variable has
nonzero slope), and together they distinguish all pairs (x,y).
Given any four tuple with one point per group, choose u,v to
make its output labels happen at the given input labels. The
resulting design is one of the two-Latin-square interior choices.
Each of the two leftover RS points can go to R, and the other
then goes to S; the two interiors are chosen independently.
Thus any remainder satisfying the pattern gives exactly two
geometric lifted rows. The Lean file checks the existence and
pair-injectivity of the displayed Latin model, as well as small
numeric tallies, not the complete pencil geometry.

The direct gate marks exterior tangent identities for every
successful seven-tangent partial row. Any of the 63 identities
left unmarked cannot lie in a transversal of any completion,
so an orthogonal resolution requiring every tangent is impossible.
If all 63 are marked, the gate gives no positive conclusion and
the exact shared-cover fallback applies. No list of interiors is
needed to run the direct gate. The fast replay uses a lazy
constructor, so absent-support chart exteriors do not instantiate
one; the audit replay builds options to run an independent
older lookup implementation.

## Placement and one-zero completeness

Each nine-edge packet is placed in a 3×3 grid whose rows and
columns consist of matching triples. The two ordered partitions
into those triples matter, assigned to the two complementary
depth-two types. Permuting the three rows or three columns
only renames depth-two point labels, so they are sorted by
least edge index. This normalization does not quotient
transposition of the two partitions themselves. The primary
grid generator places nine distinct edge labels and checks
row/column disjointness; the independent generator enumerates
partitions into matchings and pairs partitions with all nine
cross intersections singleton. They agree on the full ordered
grid signature, with option counts (2,2,2) and (2,4,2).

Permuting the assignment of the packets to the three
complementary-pair classes is also only a relabeling: the
permutations of four planes act on those classes as all of S3.
For example, swapping plane labels 0 and 1 fixes one class
and transposes the other two; using different transpositions
gives distinct transpositions of the classes. Any needed swap
within a complementary pair is represented by ordered grids.
The failing orientation may relabel, but one failure remains
sufficient.

For every placement, enumerate **all** eight sign systems
from the [eight-sign gauge](https://github.com/derekblair/math-proofs/blob/e648970598bc463222fdab87e0bef0b3998c03a6/research/tomar-pencil-eight-sign-audit/AUDIT.md),
each once with a callback that never stops early. Affine gauge
chooses one representative per singleton relabeling orbit,
which preserves the missing-support property. Exact literal
Latin incidence cover independently verifies every one of
the 24×8 sign counts. Every emitted normalized exterior passes
the 780 distinct point-pair check in one full choice of
interiors. The direct gate agrees identity by identity with
the previously audited interior lookup on all 2,064 exteriors
and the PG(3,3) positive control, and also agrees on the
geometric row counts. PG preserves all external supports and
its fallback again accepts exactly three interior pairs.

## Replay

Node.js and Lean 4.27 only, no third-party dependencies:
  set -e -o pipefail
  sha256sum -c SHA256SUMS
  node check.js | diff -u CONTROL.log -
  node check.js --fast | diff -u CONTROL.log -
  lean Support.lean | diff -u LEAN.log -

The fast run deliberately skips redundant literal, lookup, and
point-pair crosschecks; it performs the complete affine enumeration
and exact direct gate, with exact fallback if ever needed. No
wall-clock acceleration measurement is claimed.
