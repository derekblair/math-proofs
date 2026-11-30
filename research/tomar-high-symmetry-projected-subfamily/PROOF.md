# Projected exclusions in an exact high-symmetry Tomar pencil subfamily

**Scoped result.** In the nonconcentrated pencil two-zero layer,
consider every unordered packet orbit whose zero stabilizer has order
at least six and whose number of complete two-zero chart orbits is
at most 40. The scope is exactly 59 unordered packet orbits, 418
chart orbits, and 10,512 internally normalized literal placements
for the fixed packet representatives. The projected-tangent support
gate excludes **106** of the chart orbits (representing **1,064**
literal placements) before singleton assignment. These are precisely
all chart orbits of **21 whole packet orbits** in this subfamily.
The other 38 packet orbits have no missing-support exclusion.
This does not say that any of the 312 support-positive chart orbits
has an affine completion or an orthogonal resolution.

One of the 21 was previously excluded by the published projected
gate, namely (29131,117178372,17010224); the other 20 are distinct
from it and the three other individually excluded prior families.
The scope is defined by the exact prior census parameters, not by
sampling. No claim extends to the other canonical partitions or
to outside the four-plane pencil profile.

## Generating the predetermined scope

census.js is the prior full exact nonconcentrated two-zero census
with one additional diagnostic line for each canonical packet
orbit of zero stabilizer order at least six. It enumerates all
canonical orbits before any projected gate is used. As a check, it
still asserts the full totals of 226,694 packet orbits and
3,177,800 full chart orbits. Its diagnostic has exactly 66 lines,
of which precisely 59 meet the at-most-40 chart bound. check.js
also compares an explicit canonical orbit key under all 1,296
zero-group relabelings to rule out accidental duplicates in this
diagnostic.

For each selected partition, check.js independently reconstructs
all ordered row/column grid pairs for each of the three packets;
again the grid set from the row-cell backtrack equals that from
the independent matching-partition enumeration. Sorting within the
partitions merely chooses names for the literal twin points.
The Cartesian product yields the literal placements. Zero
relabelings permuting the chosen packet set are paired with every
compatible permutation of the four plane names. Compatibility
means the induced permutation on the three complementary label
classes equals the zero permutation's action on the packets.
There are exactly four plane permutations for each zero
stabilizer element. A grid is mapped by transporting its edge IDs
and transposed precisely when the plane action interchanges its
two complementary types. No other identifications are applied.

This explicit group action computes full orbits of placements
by listing all images of each unvisited representative. It does
not use the upstream Burnside count when finding representatives.
Orbit-stabilizer and exhaustive literal coverage are checked.
The resulting 59 exact individual orbit counts and zero
stabilizer sizes agree with the upstream census.

## Projected support checks

For a given full-chart representative, use the subgroup fixing
that chart to act on the twelve ordered plane pairs. Keep one
representative of each resulting direction orbit. Under the group
action every persistent zero, depth-two point, line identity
and singleton color is transported together. The order of the
two omitted R/S types may interchange, which preserves their
symmetric multiplicity and residual-label requirements. Thus
missing support is invariant with orientation transported, and
one failing direction suffices for the full chart and hence its
orbit.

Apply the necessary [published projected-tangent condition](https://github.com/derekblair/math-proofs/pull/165)
before affine singleton enumeration. A real resolution would
partition all 63 exterior identities into nine projected rows,
so at least one absent identity is a complete obstruction. The
run checks 3,264 direction representatives, stopping each chart
at its first failure. Every negative certificate is independently
replayed on the complete row set using both the pooled-singleton
triple and the first-uncovered-zero algorithms. This second method
checks identical row signatures, not just counts. For survivor
charts each direction orbit representative has full support in
the first exact enumerator. No exact-cover failure is included
in these totals and no timeout is treated as a rejection.

## Replay

Node.js and Lean 4.27; no packages or network access needed.
  set -e -o pipefail
  sha256sum -c SHA256SUMS
  node census.js | diff -u CANON-RAW.log -
  node check.js CANON-RAW.log | diff -u SUPPORT.log -
  lean Orbit.lean | diff -u LEAN.log -

Orbit.lean verifies the abstract obstruction transfer and numeric
margins, not the complete geometry or JavaScript enumeration.
Optional --audit-all also runs the independent row enumerator for
support-positive directions. Optional --cover seeks additional
projected-cover obstructions with a cutoff; these are outside
the checked support-only totals, and cutoff is treated as unknown.

Primary context: [Tomar's geometry](https://hexagonmath.org/pdf/2611.00389v1);
[published nonconcentrated census and gates, PR #165](https://github.com/derekblair/math-proofs/pull/165).
