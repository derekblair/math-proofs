# Twenty-one flips are impossible at half-distance 160

This excludes twenty-one flips in both remaining profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The odd flip counts one through nineteen remain at 160. The result
uses exact computation plus the structural reductions, not Lean.

There are 19 ternary spectral sites. We can require an affine
split of smaller size four, five, or six. Indeed the local
signed-moment calculation excludes sizes one and three. If sizes
four through six were also absent, the only smaller weights would
be 2,7,8,9. The exact MacWilliams replay yields 17 admitted
moment vectors, each with at least four weight-two words.
If no word has weight four, two weight-two supports must
intersect, since disjoint supports add to a weight-four word.
Two intersecting edges force their third triangle edge by addition.
There is no fourth distinct edge meeting all three. Thus at most
three weight-two words are possible, a contradiction.

## Small-side shapes

The [local palette and inverse-pin arguments](RANK-EIGHT-D166-TWELVE-FLIP-EXCLUSION.md)
exclude small correction counts through ten and odd counts.
The [twelve-correction phase replay](RANK-EIGHT-D164-FIFTEEN-FLIP-XOR-DIRECTIONS.md)
requires at least four occupied paired sites if k=12 survives.
For small spectral hull ranks at most four, there can be no change
from the reference phase. The exact weighted signed-moment test
from [the high-flip case](RANK-EIGHT-D160-TWENTYFIVE-FLIPS-EXCLUDED.md)
then gives the small-side rows below. A rank-five side of size six
is a signed affine basis of centered weight 84. The rank-three
weight-48 shape is supported in an affine hyperplane and requires
at least one occupied pair; the rank-two weight-32 flat requires
at least two.

| k | Possible (spectral size, centered weight) |
|--:|:--|
| 12,14 | (6,84) |
| 16 | (6,48), (6,72), (6,84) |
| 18 | (4,32), (4,80), (5,88), (6,48), (6,72), (6,84) |
| 20 | (4,32), (4,80), (5,88), (6,48), (6,72), (6,84), (6,96), (6,120) |

## Opposite-side geometry

The opposite side has spectral size 13,14, or 15, correction
count 21−k−p and centered weight 149−3p−w_small. Its centered
zeros outside the small centered support each require one of the
p collapsed pairs. For small rank r, the small support is a union
of q=w_small/2^(7−r) cosets of a (7−r)-dimensional period.

For each opposite normalized row, enumerate every period. One
safe prefilter counts pairs of opposite zeros with difference in
that period: if at least N of the zeros occupy q cosets, the
number of in-coset pairs is at least the sum of binomial counts
for the equal-as-possible distribution of N objects into q bins.
Test the actual least-populated cosets after that prefilter.

For rank five and weight 84, the small zeros in the five-dimensional
quotient have Hamming weights zero or three in signed affine basis
coordinates. Ten are on one affine half, with one on the other.
For rank four and weight 88, they have weights one or four, giving
four on one half and one on the other. The sharper geometry test
enumerates the affine half and its orientation for these two types.
Both restrictions are invariant under affine renormalization.

| Opposite size | Full affine rank input rows | Pass arbitrary-coset geometry | Pass basis-half geometry | Inverse pin passes |
|--:|--:|--:|--:|--:|
| 13 | 50,678 | 754 | 75 | 0 |
| 14 | 300 | 83 | 83 | 0 |
| 15 | 359,477 | 0 | 0 | 0 |

The only possibly deficient opposite target has size 13, k'=6,
weight 62, and at most one occupied paired site. Rank five would
force a centered weight divisible by four; lower ranks are
excluded by the correction phase and XOR restrictions. The exact
rank-six shape normalization leaves 1,534 rows of weight 62.
Both pairing counts were replayed, yielding no sign pins in all
3,068 results.

## Reproduction

Run `python3 rank-eight-d160-w21-short-code.py` to verify the
weight-two obstruction. Pass the output of
`rank-eight-d160-w21-small-shapes.py` into
`rank-eight-d160-w21-opposite-targets.py /tmp/flip21`, which
writes the scalar, geometry, and pin-cap target lists.

For s=13,14,15, compile the C++20 tools
`rank-eight-d160-opp-target-shapes.cpp`,
`rank-eight-d160-opp-zero-general-geometry.cpp`,
`rank-eight-d160-opp-zero-basis-half-geometry.cpp`, and
`rank-eight-d160-opp-target-pins.cpp`. Set e=s−8.
Pass `e 7 /tmp/flip21/opp{s}.targets` to the shape generator.
Pass the generator output to either geometry checker with
`e /tmp/flip21/opp{s}.geo.targets`. Feed only the positive-mask
geometry rows to the pin checker with
`e /tmp/flip21/opp{s}.caps`, retaining just the extra points,
their signs, and k' as input.

For the deficient target, compile
`rank-eight-d160-w21-deficient13-shapes.cpp` and run it as
`6 13`; retain rows with third field 62. Run the compiled
`rank-eight-d162-w8-deficient-means.cpp` with
`13 1 0 row...` and `13 1 1 row...` for each line.
Only the pin count is needed.
