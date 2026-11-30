# Disjoint omissions: one of the opposite-arm pairs is five-leaf dominated

This exact branch of the six-mark marked-tree calculation starts from
four thin five-support arms at the ends of one common edge. Their two
unordered omission pairs are disjoint. This does not close the case
when **neither** opposite-arm pair is dominated as defined below. No cut
screen is used in the calculation. The previously established full
thin profile catalogue (and earlier five-leaf base case) is a dependency.

Choose the first arm at each end as one pair, and the two remaining arms
as another pair. Let the four actual tied loads be A, C and B, D in this
pair order. Normalize the first fork orientation L(A)+R(B);
one of the two second orientations is enough. For choice t, matching
is equivalent to

    A xor sigma^t C = sigma (B xor sigma^t D)

on all six labels. Sigma exchanges the old A and C palette colors while
fixing B. Each side has XOR total 0 for t=0 and B for t=1. For a fixed
opposite-arm pair we record the **entire** two sets of possible left-side
differences, not their marginals. The two omitted roles in that pair
are different, so at their respective coordinates only one input arm
can contribute. Condition on those two independent private loads, then
add the other three independent color coordinates in a 64-bit XOR
table. The sixth color is implied by the XOR total. This gives two
1,024-bit exact paired sets on the five encoded coordinates.

A pair dominates a five-leaf pair stencil if each of its two full
difference masks contains the corresponding mask from a pair of genuine
five-leaf arm profiles. Containment is simultaneous (the same five-leaf
pair is used for both masks). An arm itself need not contain any of the
105 five-leaf profiles. A match with lower paired masks is sufficient to
give a matching physical flow by restoring the actual original tuple at
the witnessed coordinate.

## Exact stages

* Canonical thin five-support full profiles can be conservatively
  replaced by contained profiles, discarding cut information (safe
  since this branch is completely cut-free). There are 17,595 lower
  literal profiles up to labels; normalize the first arm by S4 on the
  pair's four shared roles, leaving 775 relative representatives.
  Enumerate all 13,636,125 paired joins. For each normalized difference
  pair, test for a contained five-leaf difference pair covering both
  orientations. A 16-bit projection index produces a safe superset
  of possible subset witnesses and the full 2,048 bits confirm actual
  containment. 12,883,086 joins pass; 753,039 misses deduplicate
  to 747,105 exact difference pairs.
* The placed five-leaf family on the other side has 132,300 literal
  relations. The two omitted roles have 12 possible ordered
  placements among the four nonomitted roles of the first pair.
  Other relative permutations are already represented in the fully
  labelled five-leaf catalogue. When relabeling reconstruct the
  sixth coordinate separately for XOR total 0 or B, and apply sigma.
* Independently check the 747,105 exact residual relations against
  the whole placed five-leaf family. Invert each of the 2,048 color
  coordinates into a bitset of catalogue entries carrying it, and for
  each queried relation remove these entries for every color it
  carries, stopping only if no candidate remains. All queries end
  with zero remaining entries (25,033,694 selected color-coordinate
  rows, 19,690,201,787 active machine-word updates). Thus each
  residual relation has a valid physical match with **every** eligible
  five-leaf relation. Symmetry lets either opposite-arm pair be the
  one that contains a five-leaf pair.

When both opposite-arm pairs are five-leaf dominated, the separately
verified all-five-leaf base applies, by the same monotonicity.
The present result therefore eliminates any disjoint quartet for
which at least one of the two opposite-arm pairs is five-leaf
dominated in a chosen conservative lower realization. Counts concern
the normalized catalogue search and are not rates for real tree data.

The exact residual when both pairs are nondominated remains unresolved
here. No claim is made for longer common cores or the general
six-mark conjecture.

## Reproduction

Run `./replay.sh /path/to/verified/profiles.txt` with GNU C++20,
Python 3, and Lean 4.27. The catalogue byte hash is pinned and replay
uses a temporary directory for the several hundred MB of generated
profiles. Source only. Ordinary Lean verifies the pointwise palette
identity. The independent 2,000 literal synthetic controls compare the
two packed opposite-pair orientations (including affine reconstruction
and label permutation) to the direct six-mark fork products, with
1,279 true matches and 721 true misses.
