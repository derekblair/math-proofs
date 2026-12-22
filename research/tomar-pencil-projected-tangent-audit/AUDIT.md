# Exact pre-singleton projected tangent exclusion

This audit concerns the four-plane pencil profile in the Tomar
incidence model, at a **fixed literal two-zero placement**. It
gives a necessary condition for a matched orthogonal resolution.
It does not identify remaining candidates in the full census or
establish an ambient geometry outside the profile.

## Why the projection is sound

Fix distinct planes P,Q and let R,S be the other two. By the
published matched-row argument, a concrete transversal contains
exactly one R-interior tangent at a PR point and exactly one
S-interior tangent at a PS point. The other seven tangents are
exterior: three through the three singleton points of P and one
through each of two distinct PR and two distinct PS contacts.

An exterior tangent identity is independent of how the
singletons are indexed. A 0022 line is already concrete; a 0112
line is specified by its zero and its assigned leftover slot at
the depth-two point, which also fixes its two singleton colors.
In the projected data we pool the 27 identities through
singleton-P contacts; this permits repeated eventual singleton
contact points, the intended relaxation. Each of the six other
contact points has six exterior identities. We keep all 63
specific identities, never identifying two different
zero/slot or 0022 labels.

Forget the identities of the nine outside singleton points
while retaining their colors Q,R,S. Keep the nine zeros and the
nine outside depth-two point identities, 18 persistent literal
points. Every actual row then satisfies each of these necessary
conditions:

1. It has seven distinct exterior identities: three from the
   pooled singleton-contact list and one at each of two
   distinct PR and two distinct PS contacts.
2. Its seven exterior tangents are pairwise disjoint on the
   18 literal outside points.
3. Their outside singleton multiplicities are (3,2,2) in
   colors Q,R,S. The internal R/S lines consume the remaining
   one R singleton and one S singleton.
4. The four uncovered literal points consist of one QR,
   one QS and two RS points, as required by those interior
   lines. In particular every zero is already covered.

A full row need not be recoverable from its projection (e.g.
the two RS allocations can have the same exterior projection).
Nor must an arbitrary projected row lift. Nevertheless an
orthogonal resolution uses every exterior tangent once, so its
nine projected rows give a disjoint cover of all 63 identities.
An unsupported identity certifies impossibility; an exhaustive
failed projected cover also suffices. A passed support test or
projected cover is not a positive incidence result, and a
projected cover search which times out is not a negative result.

## Exact enumeration and symmetry

One enumerator bins disjoint triples of pooled tangents by
color counts and joins them to choices at the four depth-two
contacts. A second traverses the first missing zero with its
possible tangents and then checks the residual conditions.
Every tangent in these charts contains a zero, so following
the first uncovered zero uniquely determines the traversal
order for a given set of disjoint tangents; it does not lose
rows. The two scripts' sorted complete row signatures agree.
The PG(3,3) control has 10,368 projected rows, full support and
a projected cover for every orientation. An additional
independent direct 27-point transversal search in concrete
PG finds 648 rows per orientation; each directly mapped
seven-identity projection is in the computed projected rows.

Each packet's ordered grid signature is checked independently
by (i) placements of nine edges in cells with disjointness in
both directions, and (ii) ordered pairs of 3-edge matching
partitions with all nine cross intersections singleton.
They give two ordered grids per packet for both new families,
hence eight placements per family. Internal row or column
ordering renames the three depth-two points: no geometry
changes. Grid transposes are not quotiented. Relabeling the
four plane names permutes the three complementary-pair
classes; the action is onto S3 because plane transpositions
give different transpositions of the classes. Any induced
individual grid side swap remains among the ordered grids.
The conditions above commute with relabeling since P,Q,R,S
and every label/remainder requirement are renamed together;
only the exterior order tags are unchanged. One failing
orientation remains a failure after relabeling. As a direct
control, the script checks the full projected row signature
on one chart of each new family under all 24 plane
permutations and checks the six induced class permutations.

The zero relabeling group permutes the three triples on
the pencil lines through O and permutes each triple
internally. Indeed an incidence relabeling preserving the
pencil/zero structure must preserve the three distinguished
zero-only pencil lines through O as a set. This is the full K333 point
group S3³ ⋊ S3. The replay enumerates its 6^4 elements and
sorts the three packet masks before comparison. The two
new families and both previous low-count families have
four distinct canonical keys, so neither new exclusion
duplicates the earlier two under these relabelings.

## Scoped result

All eight placements of (29131,117178372,17010224) have
two unsupported identities at (0,1). All eight placements
of (29131,691764,133496832) have three. These placements
are rejected before any one-zero singleton indexing.
An optional, independent affine enumeration of all eight
signs reports 16,384 normalized exteriors per placement,
i.e. 131,072 per family and 262,144 combined. That optional
count is not needed for the exclusions.

Controls: all eight placements of the old
(276122,16976229,116965376) family also fail (one missing
identity). All 16 old (287635,3343468,130586624) placements
pass the cheap support test; that family still needs its
previous singleton-dependent obstruction. No claim is
made about other packet partitions or about realizability of
any projected-positive chart.

## Replay

Node.js and Lean 4.27 only. No internet or third-party dependency.
  set -e -o pipefail
  sha256sum -c SHA256SUMS
  node audit_control.js --quick | diff -u AUDIT.log -
  node audit_control.js --quick --skip-affine | diff -u GATE.log -
  lean Projection.lean | diff -u LEAN.log -
The Lean checks are the contact/color budgets, abstract
support implication, and numeric tallies. The concrete
projection geometry and row enumerators are written proof
plus exact Node controls, not fully Lean.

References: [previous matched-row lift](https://github.com/derekblair/math-proofs/pull/165),
[pinned eight-sign audit](https://github.com/derekblair/math-proofs/blob/e648970598bc463222fdab87e0bef0b3998c03a6/research/tomar-pencil-eight-sign-audit/AUDIT.md),
[Tomar's model](https://hexagonmath.org/pdf/2611.00389v1).
