# Unordered matched lines and a common compatibility test

## Exact reversal symmetry for literal interiors

Let two selected planes P and Q share the line L in the 40-point Steiner ambient design. Every ambient block outside P meets P exactly once. Through an outside point the 13 joins to the points of P are distinct and exhaust its 13 ambient blocks. The same holds for Q.

For a fixed interior choice, a transversal at (P,Q) consists of nine tangent blocks whose P contacts are the nine points of P outside L and whose free triples partition the 27 points outside P. These nine ambient blocks are therefore disjoint and partition the 36 points outside L. Conversely, nine ambient blocks partitioning those 36 points cannot include a block contained in P, since every line of P meets L. Each then meets P in one contact, and the partition forces one of each contact and a partition of the free triples. The same correspondence holds for Q.

Thus each direction and the unoriented exact cover of the 36 points by blocks avoiding L give exactly the same rows when identified by ambient block IDs. They also give the same list of 81 tangent block identities. Any orthogonal resolution in either orientation is exactly an exact cover of those identities by nine such rows. This proves redundancy of reverse orientation for both the pencil and triangle profiles, even when the interior choices themselves are arbitrary. It applies to exact row lists and pair relations, including negative cases. It does not depend on any projective-space symmetry.

## Symmetric projected check before singleton assignment

For the pencil profile, discard singleton identities as before. Remove the shared line L=PQ. There remain 24 literal zero and depth-two points, and 63 eligible exterior tangent slots. An eligible slot is simply an exterior line avoiding L, as known from the two-zero chart and its forced one-zero slots. A projected row uses seven eligible slots disjoint on these 24 literal points, with totals 3,3,2,2 in singleton colors P,Q,R,S. Its six leftover literal point labels must be PR, PS, QR, QS, RS, RS. In particular every zero is used.

To match the earlier directed condition, the count three in singleton P selects three pooled singleton contacts. Exactly two of each of PR and PS are used because each has one literal point left. Exterior slots meet P exactly once, so those are the four other chosen contacts. Dropping the P contacts gives the former 18-point free model, with leftovers QR, QS, RS, RS and singleton counts Q,R,S of 3,2,2. The same reasoning runs backwards, and exchanging P,Q preserves the symmetric test. Therefore the two directed projected row sets, including unsupported tangent IDs and any projected cover decision, are exactly equal. Use six shared lines rather than twelve oriented checks.

The saved Node replay in [verify.js](verify.js) compares actual row identities and eligible tangent IDs. The independent projected reconstruction covers the literal zeros directly and checks capacities and leftovers. It agrees with both directed generators on 534 unordered-line instances from 89 literal controls spanning seven nonconcentrated packets and PG(3,3). The independent whole-point exact cover agrees with both literal directions on 162 unordered-line instances across 27 fixed exterior/interior combinations, including pencil and triangle projective controls and pencil nonconcentrated variants. The maximum literal row count was 648. These are implementation controls for an exact written equivalence. The Lean file checks the incidence-to-partition equivalence and its reversal abstractly, from explicit plane/contact hypotheses. The full geometry and projected enumeration are not formalized in Lean; no runtime benchmark is asserted.

## Combine different matched lines, including opposite pairs

For any two distinct shared lines through O, the ambient spreads are distinct. In an actual plane each spread comes from a point outside the arc. Two distinct spreads then share at most one ambient block, since the corresponding points lie on a unique projective line. This holds whether or not the shared lines have a selected plane name in common. Projection retains exterior tangent slot identities, so two selected rows from different matched lines can share at most one exterior identity.

A single generalized exact cover implements this necessary condition before singleton assignment. Use mandatory columns (matched line, eligible exterior identity), with each of the 63 identities covered once per line. Each candidate row covers its seven mandatory columns and up to 21 optional columns indexed by unordered pairs of its exterior identities. Optional columns are globally used at most once. One can omit a pair if it does not occur among projected candidates for two distinct lines. The solution is exactly a collection of compatible exterior projections for the selected lines. Success may still fail after singleton assignments or after enforcing the interior and remaining ambient blocks.

There are 45 common eligible exterior identities for two distinct lines whose plane labels overlap, and 54 for complementary pairs. Indeed, the 81 exterior slots off O consist of 27 two-zero lines and 54 one-zero slots. For a line of one depth-two type, exactly nine of each hit that line, leaving 63 eligible. Two such 18-slot excluded sets are disjoint except that complementary types exclude the same nine two-zero lines. The replay independently checks both intersection sizes on every projected control.

Exploratory finite controls used a packed generalized cover. PG(3,3) has a compatible projected witness for the opposite pair (01,23) and for the three lines (01,02,03). The maximal-stabilizer family (22070433, 69802250, 42345044) also has a projected opposite-pair witness in its first placement, even though that packet is excluded by a later exact test. Other exploratory budgets were inconclusive. No additional packet exclusion is attributed to compatibility in this run.

[Existing exact binary test](https://github.com/derekblair/math-proofs/blob/e648970598bc463222fdab87e0bef0b3998c03a6/research/tomar-binary-interior-gates/PROOF.md). [Pinned projected audit](https://github.com/derekblair/math-proofs/blob/c73e2ed5210d87c3abd2e64d0b4709f0e6bccb01/research/tomar-pencil-projected-tangent-audit/AUDIT.md). [Tomar’s orthogonal resolutions and parallel classes](https://hexagonmath.org/pdf/2611.00389v1).

## Replay

Run `node verify.js` to regenerate the exact full-row-support comparisons.
Run `lean UnorderedPartition.lean` with Lean 4.27 and Mathlib to check the
incidence-level reversal proof and its assumptions.
