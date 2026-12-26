# An audited 25-point eight-cut atlas and one signed-class exclusion

This concerns the 25-point, rank-eight, weight-136, half-distance-158
branch of [Lou, Xu and Wang's Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
The minimum cut is eight, and the short tangent rank is five, six, or
seven. The atlas covers short configurations, not whole 25-point
configurations and not the full nonlinearity problem.

## Complete local signed intake

Normalize a short affine basis to zero and the unit vectors, and
use an affine sign function to make its signs positive. Enumerate
the remaining sites and signs. This gives 1,300 rows at rank five,
114 at rank six, and one at rank seven. The relation-space signatures
give respectively 11, six and one signed affine classes.

Independently, for each representative, enumerate its ordered affine
bases and re-normalize its coordinates and signs. The generated
basis-normalized sets are pairwise disjoint and their sizes sum to
the complete intake counts. This tests the atlas without relying on
the relation-space classification. None of this geometry is asserted
formalized in Lean.

## Rank-five class 9 is impossible at any correction count

The signed representative is
`0:+,1:+,2:+,3:−,4:+,8:+,16:+,28:−`.
Its ternary-centered short Walsh row has exactly eight nonzero
entries, all of absolute value 32. The other 120 entries vanish.
For each nonzero entry A, the signed palette for A−3T forces
the corresponding correction coefficient T to have the same sign
as A and magnitude at least ten. The scalar cross sum is therefore
at least 8·320=2,560. But its Parseval identity gives 128(k−q),
where k≤18 is the local correction count and q≥0 counts corrections
at ternary zeros. This is at most 2,304, a contradiction without
any opposite-side assumptions. Lean 4.34.1 verifies the palette
implication and the eight-term contradiction using only standard
axioms. The identification of the chart and the geometric reduction
are external to those lemmas.

## Projection screen across the local atlas

Extend the previous singleton checks to every nonzero character in
the span of the selected basis. If the short split size is s, the two
ambient cuts require the opposite coefficient V to satisfy
|V|≤1+2s. Zero XOR also imposes V≡1 mod 4. The join tests both
conditions for every quotient lift. For rank five and rank six extend
any basis of fewer than three singleton characters by repeatedly
adding the direction whose new coset minimizes the sum of the squared
bounds. Keep all four singleton characters where there are four.

The strongest rank-six charts retain about 0.47% of the labelled
zero-XOR occupancy sets. The strongest rank-five charts retain
about 0.78%. These are unsigned necessary conditions; no full
class is eliminated by the projection census itself. It covers
all 17 rank-five and rank-six signed classes as unsigned geometries.
The rank-seven class needs a separate higher-dimensional attack.

Run the intake and direct-basis audit scripts on the supplied atlas.
Build `M25SpanProjection.cpp` with C++20 and run the executable with
`extend < m25-eightcut-full-projection-input.txt` to regenerate
the 17 full-span counts. The unchanged singleton mode reproduces
the ten previous singleton-only totals; a separate direct
checker verifies all eight of the old dimension-at-most-two full
spans. The high-dimensional and extended counts remain external.
