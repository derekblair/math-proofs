# Complete two-line compatibility audit of the Heisenberg Kirkman resolution

This passes from single-line existence to pairwise compatibility in the exact
published [Tomar Example 8.3, p. 18](https://hexagonmath.org/pdf/2611.00389v1).
It is a finite result for this one group resolution and its labels, not a
claim about other Steiner systems, all resolutions of the affine triple
system, or existence of a projective plane of order 12.

## Statement and counts

| Graph types of two lines | Line pairs | Compatible resolution pairs (total) |
|---|---:|---:|
| Connected, connected | 36 | 0 |
| Connected, split into three K9s | 36 | 0 |
| Split into three K9s, split into three K9s | 6 | 324 |

Thus **no connected line in this specific labelled system admits a
compatible partner**, including a split partner. The six split pairs
have exactly 54 compatible resolution pairs each. Even the four triples
of split lines fail the three pairwise compatibility tests simultaneously,
so no three distinct lines in this specific system admit compatible
resolutions, concurrent or otherwise. Each of the nine connected
lines has 81 resolutions; each of the four split lines has 375. The 13 actual
projective lines, 135 transversal classes per line, and four/nine component
classification were already reported in Example 8.3. The scope of this
checkpoint is the finer resolution counts and complete pair/triple compatibility classification.
It does not answer Problems 8.1 or 8.2 for general systems.

## Exact enumeration

1. Use the 27 triples in the displayed group multiplication of Example 8.3.
   Every order-three subgroup has two nonidentity generators; keep the
   smaller code. Construct all 13 lists of nine literal left cosets,
   check their partitions and verify the unique triple through each point
   pair. Label each class by the published projective point [x:y:z+xy].
2. For each of the 715 four-class masks, choose an uncovered point with
   the fewest currently legal triples. A legal triple is contained in the
   uncovered set and uses a class not yet used or forbidden. Each true
   transversal contains exactly one instance of the branch choice, so the
   search is exhaustive and nonredundant. The 13 masks admitting a
   resolution are checked against literal dot-product-zero lines in the
   published projective labelling.
3. Enumerate each resolution in a second exact-cover search on the 81
   nonexcluded triples, using the complete transversal roster. A chosen
   uncovered triple belongs to exactly one class of any genuine resolution.
   Union of the resolution classes covers all 81 exactly once.
4. For each unordered pair of lines, test every pair of their enumerated
   resolutions. Definition 3.3 is the cross condition: a class from the
   first resolution and a class from the second may have at most one common
   triple. Sets of actual triples are represented injectively as bit masks,
   so this check is exact. Connected components for each line are computed
   by closure under the triples of its four classes.

Run from this folder with GCC or Clang and C++17:

    sha256sum -c SHA256SUMS
    c++ -std=c++17 -O3 -Wall -Wextra -Werror check.cpp -o /tmp/heisenberg-compat
    /tmp/heisenberg-compat | diff - VERIFY.log

No randomized pruning, orbit assumption, SAT solver, or external input is
needed. This C++ replay is not itself an ordinary Lean proof.
