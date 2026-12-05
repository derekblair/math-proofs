# Tomar pencil matched-row lift: independent audit

**Scope.** Fix a literal pencil exterior and an oriented common
line P∩Q. There are 72 interior choices in each of the two other
planes R,S. The audit proves a shared enumerator for the 5,184
interior pairs and a necessary missing-tangent gate. It does not
claim a complete census or a plane-existence result.

## Bijection of lifted and literal rows

There are nine contacts in P off P∩Q: three singleton P points,
three PR points and three PS points. A row contains one tangent
through each contact and partitions the 27 points outside P.
A line not lying inside R meets it once: any point outside R
has 13 distinct lines joining it to the 13 plane points, because
a line meeting a plane twice lies in that plane, and these are
all the lines through the point. Precisely nine points of R lie
outside P. At each of the six contacts not in R, the chosen
tangent meets R at one of these nine points. At a PR contact,
an R-interior tangent contributes three such points, and an
exterior tangent none. Thus 9=6+3k forces exactly one R-interior
tangent. Likewise there is exactly one S-interior tangent. They
are at different contacts, since R∩S intersects P at O, which
lies on the excluded line P∩Q.

Choose the two contacts in 3×3 ways. At each of the other seven
choose an exterior tangent, retaining only disjoint choices.
The three singleton contacts have nine options each, and the
four remaining double-depth contacts six each. The seven
tangents cover 21 points, leaving six. In the concrete interior
transversal design for R, its tangent's three outside points
are forced to consist of one singleton R, one QR and one RS.
For S they must consist of one singleton S, one QS, and one RS.
Consequently a valid residual contains one in each of the four
exclusive groups and two RS points; the exclusive allocations
are forced, and the two ways of exchanging the RS points exhaust
the candidates. The lookup performs this label verification
implicitly by requiring both concrete tangent masks to appear
in their interior lists. Disjointness with the exterior points,
and with each other, is built into the residual split.

A complete literal row determines its two interior contacts and
all seven exterior choices uniquely, then determines its RS
allocation uniquely. Conversely every successful lift is a valid
row in every pair in the Cartesian product of its two inside
support lists. Dependence on the interiors of P and Q is absent:
their lines cannot be tangent contacts of the required kind.
Thus distribution to the 72² pairs gives exactly the lists from
literal enumeration. Each pair is accepted iff nine of its rows
exact-cover its 81 tangent identities.

The cheap gate marks each of the 63 exterior tangents used in any
lifted row. An unmarked exterior tangent occurs in no valid row
for any interior pair, so no exact cover exists for any pair.
A fully marked exterior is **not** accepted by this criterion.

## Finite replay and limitations

The dependency-free Node script reconstructs PG(3,3) from the
normalized nonzero four-vectors over F3, and four pencil chart
fixtures from literal packet masks and affine one-zero enumeration.
For each fixture at (P,Q)=(0,1), it compares sorted literal versus
lifted row identities, and separately runs both cover searches for
every one of the 5,184 pairs. The numbers of geometric lifted rows
are 1,296 for PG and 76, 110, 52, 46 for the other four fixtures.
There are 82,944, 4,864, 7,040, 3,328 and 2,944 distributed rows,
respectively. The code verifies every concrete inside tangent is
supported by eight distinct interiors, explaining the factor 64
in all five cases. It also verifies all 72 choices in a plane are
distinct and have the same interior point-pair signature. With
one option per plane, the combined family covers all 780 distinct
point pairs without repetition; hence every combination has this
same property.

All 12 orientations now replay the **shared** algorithm for
each of the five fixture exteriors. The PG fixture accepts exactly
three pairs for each orientation and all negatives accept zero.
The literal comparator is exhaustive at (0,1) only, not all 12.
The exact-cover code establishes the oriented pair decisions;
it is not used to estimate a random instance success probability.

The missing-tangent gate preserves PG and rejects 322
nonconcentrated literal exteriors at (0,1). The selected charts
were deterministic: two prefixes of 32 exterior labelings,
and all 256 and all two labelings from two other first literal
placements. The latter exhaustion is tested by attempting the
next index and confirming none exists. Missing-support ranges
for the batches are 7–9, 10–11, 1–17 and 5–7 out of 63.
The gate certifies these negatives for all pairs; the code does
not repeat a redundant cover search on every one of the 322
inputs after the obstruction. Pair coverage is checked for each
sample when its full chart is constructed. The 322 inputs are
not an exhaustive set of exterior candidates or packet layouts;
even for the two exhausted charts no claim is made about other
placements in the same packet partitions.

## Replay and sources

Requires Node.js and Lean 4.27, no extra dependencies:
  set -e -o pipefail
  sha256sum -c SHA256SUMS
  node audit_control.js | diff -u AUDIT.log -
  lean Incidence.lean | diff -u LEAN.log -
The five Lean checks certify local integer/finite allocation
claims, not the 780-pair geometry or JavaScript enumeration.

* [Pinned prior matched-line tester](https://github.com/derekblair/math-proofs/blob/e648970598bc463222fdab87e0bef0b3998c03a6/research/tomar-binary-interior-gates/PROOF.md).
* [Pinned one-zero affine charts](https://github.com/derekblair/math-proofs/blob/e648970598bc463222fdab87e0bef0b3998c03a6/research/tomar-pencil-eight-sign-audit/AUDIT.md).
* [Tomar's incidence and orthogonal-resolution model](https://hexagonmath.org/pdf/2611.00389v1).

There is no wall-clock speedup claim: the gain is sharing seven
outer choices and using a necessary early rejection.
