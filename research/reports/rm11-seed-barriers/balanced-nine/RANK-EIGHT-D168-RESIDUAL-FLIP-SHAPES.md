# At half-distance 168 only seven- and nine-flip cases remain

For both remaining rank-eight quadratic profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
five, eleven and thirteen flips are impossible at d=168, in
addition to the [one- and three-flip exclusions](RANK-EIGHT-D168-ONE-THREE-FLIP-EXCLUSION.md).
The remaining seven-flip shapes have affine rank four or five,
and the nine-flip shapes have affine rank six. These statements
do not exclude the entire distance or either full rank-eight
profile, and are not Lean-verified.

## Five flips: a gap in a binary code's weights

Use the [integer half-row method](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md).
Every frequency side has full affine rank seven in its ternary
spectrum. If the affine rank of the projected flip set is at most
three, this is the general half-row rank lemma. Otherwise the
original five flips have rank four and the pairing direction
is transverse to their affine span. The corrections on the two
sides partition the five flips. A correction of at most four
terms has affine rank at most three, and the rank lemma applies
to it regardless of the other side. If a single correction
has all five terms, its signed transform T takes odd values.
Then 2A−6T=σb with b in {12,−4,−20,−36} does not allow A=0:
the only possible T at a zero would have magnitude two or six.
So this side also has full rank, by the centered-integer lift.
This covers all cuts.

Thus each side has at least eight points, and a nine-point
side is impossible. Its centered inverse would have integer
Walsh peak at least 36 by the [twelve normal forms](RANK-EIGHT-D168-ONE-THREE-FLIP-EXCLUSION.md),
but a five-term correction gives |A|≤18+3·5=33.
Here m=23, so in the binary affine evaluation code the smaller
nonconstant-side weights can only be 8, 10, and 11.

By Parseval, their counts (a,b,c) satisfy a+b+c=255 and
49a+9b+c=256·23−23². The [dual moment formula](RANK-EIGHT-D168-ONE-THREE-FLIP-EXCLUSION.md)
then rejects all thirty triples: twenty-eight already give a
nonintegral number of dual words of weight four. The other
two, a=81 and a=97, give negative counts of dual words of
weight twenty. The Python replay checks these exact integers.

## Eleven and thirteen flips: quotient capacities

The same [quotient capacities](RANK-EIGHT-D170-FLIP-SHAPES.md)
apply here with m+w=28. Let T be the ternary Walsh support
of the unsigned flip mask and E the low spectrum. For nonzero
directions, the ternary self-convolution forces every member
of T to have a pair from E, and every pair outside T to have
another pair with the same sum. The replay enforces total
unordered pair coverage, every hyperplane cut, and projections
to quotient dimension two and three. For a projected coset
pair with one singleton and b points on the other side,
the b sums are distinct; at most W_t are in T and at most
N_t−b can be matched from other coset pairs in the same
quotient direction. Thus 2b≤W_t+N_t, in addition to total
capacity N_t≥W_t. These checks are necessary, not sufficient.

All unsigned affine supports are normalized to include
0,e_1,...,e_r in rank r. Remaining distinct columns are
exhausted, or for large r and at most five extra columns,
the rows of their coordinate matrix are put in nondecreasing
order by renaming basis coordinates. Extra columns are still
labelled, so such normalized enumeration counts can include
multiple copies of a single affine orbit. All actual affine
shapes are represented; coordinate changes preserve the
full quotient screen. An exact bitset transform is compared
with direct character sums on the first 128 leaves of each bank.

For eleven flips the only survivors of the hyperplane cut
are 162 rank-five normal forms; the two-dimensional quotient
eliminates all of them. For thirteen flips the minimum Walsh
support sizes in ranks 4..8 are 208, 136, 124, 118, 136.
Even disregarding zero, their nonzero sizes exceed the
105 available unordered pairs of m=15 points.

For the other branches, here are the numbers of normalized
sets that survive through the three-dimensional quotient:

| w | affine rank | survivors | Walsh support size |
|--:|--:|--:|--:|
| 7 | 4 | 25 | 160 |
| 7 | 5 | 6 | 136 |
| 9 | 6 | 3 | 144 |

The nine-flip normal forms are 0 and the six basis points with
extra positions (51,60), (59,60), or (57,62) in binary-mask
coordinates. In fact these are a single affine shape. In each
normal form the three nonzero affine dependencies have size six
with complements that partition the nine points into three triples.
The XOR of the points in each triple is the same vector. Translate
by that vector: each triple is then the set of nonzero vectors
of a 2-plane, and rank six forces their direct sum. The 144
required Walsh directions are exactly those whose restrictions
to the three planes vanish on one or two planes, replicated over
the four annihilator lifts. These are candidate shapes, not
witnesses. No other affine rank survives for either w.

```sh
python3 rank-eight-d168-five-flip-code.py
c++ -std=c++20 -O3 -Wall -Wextra rank-eight-d168-flip-quotients.cpp -o /tmp/d168-quotients
for w in 7 9 11 13; do /tmp/d168-quotients "$w"; done
```
