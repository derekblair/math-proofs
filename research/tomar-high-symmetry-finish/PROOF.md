# All remaining high-symmetry Tomar pencil packet orbits excluded

This finishes the **zero stabilizer at least six** subfamily of the
nonconcentrated four-plane pencil profile. It does not exclude the
unrestricted pencil profile or settle an order-12 plane question.

The exact prior two-zero census has 66 packet orbits with zero
stabilizer at least six, comprising 5,100 complete chart orbits.
The prior projected support test excluded 21 packet orbits
(106 chart orbits). The seven large-chart packet orbits which passed
that test were excluded in the preceding concrete affine-and-cover
sweep (4,682 chart orbits). The remaining 38 packet orbits (312 chart
orbits), taken directly from the frozen projected result, are all
excluded in this packet.

| Chart-count range | Packet orbits | Chart orbits | Literal placements | Affine-empty charts | Normalized exteriors | Exterior support | Interior support | Exact cover |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1–2 | 13 | 24 | 104 | 12 | 1,118 | 993 | 123 | 2 |
| 4 | 12 | 48 | 768 | 45 | 5 | 5 | 0 | 0 |
| 8–40 | 13 | 240 | 8,576 | 211 | 405 | 405 | 0 | 0 |
| Total | 38 | 312 | 9,448 | 268 | 1,528 | 1,403 | 123 | 2 |

There are no skipped counts between the listed ranges in this
scope. The counts of exteriors are normalized over both chart
orbits and the one-zero gauge; literal placements count the
two-zero assignments at the fixed packet labels, not full
ambient designs. The only two exteriors reaching the complete
81-tangent test are in packet (287973,62423298,71506456).
All 1,528 failures, including those two exact covers, occur on
the first shared line tested, (0,1).

## Scope and exact test

BASE.log is the frozen result of the earlier 59-packet, 418-chart
projected support subfamily census. Select every record having
no projected-support rejection flags. This gives exactly the
38 previously unresolved packet records. The program independently
rebuilds the ordered grid choice sets by matching partitions and
by cell placement. It obtains each chart orbit explicitly under
the zero stabilizer and compatible plane permutations, including
grid side swaps, and verifies each cached orbit and literal count.

The affine system emits every solution in the eight star-gauge
sign systems. An independent literal Latin exact cover verifies
each sign vector, including all counts zero. For each geometric
row, the concrete exterior test records which external tangent
identities occur. The interior support test rules out an entire
side when each of its 72 states requires some missing tangent.
If both supports pass, the exact-cover test checks all 5,184
interior pairs using the complete 81-tangent identity list.

The independent geometric replay uses a separate 38-column
Algorithm X row generator with literal outside points, contacts,
and two interior roles, and checks full support vectors, not
just failure counts. A separate 81-bit exact cover on independently
translated rows checks each residual cover failure. The canned
positive PG(3,3) case again has 1,296 geometric rows and exactly
three interior pairs with resolutions at its test line.

## Why six unoriented shared lines suffice

For fixed interiors, an oriented transversal at a line L=P∩Q
uses nine ambient blocks disjoint from L, one for each P-contact
off L, and its triples partition the 27 points outside P. It
therefore partitions all 36 points off L. Conversely any ambient
block partition of the 36 points off L consists of blocks not
contained in P (a P-line meets L), each incident with P exactly
once. Those nine contacts cover P outside L; the other parts
are the required triples. The same argument applies to Q.
The eligible block list is the 81 ambient blocks avoiding L in
either orientation, so the exact-cover tests agree. The driver
uses only p<q. In this scope no test goes past the first line.

## Replay

Node.js and Lean 4.27 only. No packages or network:
  set -e -o pipefail
  sha256sum -c SHA256SUMS
  node check.js --max=2 | diff -u CHECK-2.log -
  node check.js --min=4 --max=4 | diff -u CHECK-4.log -
  node check.js --min=8 --max=40 | diff -u CHECK-8-40.log -
  node check.js --max=2 --skip-literal --independent-absent | diff -u CHECK-2.log -
  node check.js --min=4 --max=4 --skip-literal --independent-absent | diff -u CHECK-4.log -
  node check.js --min=8 --max=40 --skip-literal --independent-absent | diff -u CHECK-8-40.log -
  lean Totals.lean | diff -u LEAN.log -

Lean checks the abstract equivalence via block partitions and
aggregate arithmetic, not the entire geometry or finite search.

[Tomar's geometry](https://hexagonmath.org/pdf/2611.00389v1);
[prior census, projected gate and matched-line replays](https://github.com/derekblair/math-proofs/pull/165).
