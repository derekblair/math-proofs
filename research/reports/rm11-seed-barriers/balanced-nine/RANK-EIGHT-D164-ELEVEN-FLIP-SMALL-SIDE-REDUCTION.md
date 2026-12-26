# Eleven flips at d=164 require at least 33 small directions

This narrows the eleven-flip branch of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4)
at half-distance 164. The branch remains open. No Lean
verification is claimed.

Here the 23-point ternary spectral support has full affine
rank eight. No side of size at most seven is possible:
with at most eleven flips an even correction count is at
most ten, so the general [ten-term small-side exclusions](RANK-EIGHT-D166-TEN-FLIP-COMPLETE-EXCLUSION.md)
apply, and an odd count would force full rank and hence
at least eight spectral sites. In the 23-point affine code,
exact dual moments reject all but 26 of the 3,999
second-moment candidates with smaller weights in
{8,9,10,11}. Every remaining enumerator has at least 33
directions with smaller side size eight.

## Full-rank sides

For a full-rank side of size eight, normalize the signed
affine basis to positive and write the integer row A by the
frequency Hamming weight j. Its values for j=0,…,7 are
−1,−1,3,3,−9,−9,27,27. Reducing the palette
2A−6T=σb modulo eight shows T≡3 modulo four everywhere.
Consequently its correction locations have XOR zero, and
the correction count k is odd. If n(y) is the number of
negative signed-character terms in T=k−2n(y), a direct
scalar palette check gives the phase formula over F2
```
phase(σ)(y) = bit1(n(y)) + bit1(wt(y)) + c_k,
c_k = 1 for k=7 or 9, and 0 for k=3,5,11.
```
In particular there is no free choice of the quadratic
phase once the signed correction set is chosen.

At the eight affine-basis peaks, three terms cannot
achieve the required common T. Five terms would again
have exactly one negative sign there, four positive
disjoint bit supports, and the negative site their union.
The previous [paired five-term check](RANK-EIGHT-D166-EIGHT-FLIP-COMPLETE-EXCLUSION.md)
handles up to three occupied paired sites. With four paired
positives their total weight is 4 or 7, neither allowed
for an unpaired negative. With three paired positives and
one unpaired positive, the total weight is 5 or 6, neither
allowed for a paired negative. In those counts the paired
sites have weights 1, 4 or 7, and unpaired positives 2 or
3; the four supports are disjoint. If all five sites are
paired there are only two patterns up to axis permutation,
positive weights (1,1,1,1) or (1,1,1,4), and the exact
magnitude check rejects both. Hence only k=7,9,11 remain.

The full-rank size-eight spatial row has weight 85. If
there are p collapsed pairs, the opposite side therefore
has 15 spectral sites, spatial weight 54−3p, and 11−p−k
correction sites, by the [two-sided weight identity](RANK-EIGHT-D164-THIRTEEN-FIFTEEN-FLIP-EXCLUSION.md).
For k=7, the prior unpaired and one-paired tests imply at
least two occupied paired sites, so the other side has
at most two correction terms, just as for k=9 or 11.

## Deficient sides

The only even correction counts to check are six, eight
and ten (four or fewer force full rank). For six independent
projected sites, at least one paired site is handled by
the exact six-term rank-six inverse test allowing up to
five paired slots: all 216 size-eight affine-phase joins
fail the sign condition for each allowed number of paired
slots. With no paired site, use a spatial complement
through the representatives and the existing six-site
proof. A four-point dependence forces the exterior pair to
coincide upon restriction to the A-zero half, producing
too small a quadratic rank, irrespective of cancellation.
A six-circuit or a lower rank is ruled out by the prior
phase or rank argument. These cases exhaust six sites.

For eight terms with nonzero XOR, the uniform eight-term
phase replay has no sign matches regardless of pairing.
For zero XOR, projected ranks up to five and the unchanged
phase have already been excluded. The sole size-eight
rank-six hull of the eight-circuit calculation requires
*all eight* correction inverse sites to be zeros of a,
which is incompatible with any unpaired correction.
At most three of eight occupied corrections can be paired
with eleven original flips. Thus a deficient size-eight
side requires ten corrections.

For those ten corrections with nonzero projected XOR, the
spectral hull is a six-dimensional affine half. The absent
half has n even and phase 1+bit1(n); on the active half n
is odd and A=2B with B odd. Enumerate the signed affine
basis plus one extra spectral point in dimension six.
The exact palette gives an affine sign factor on the active
half after removing bit1(n). Hence the whole phase is
1+bit1(n) with an affine modification on the odd half.
We can enumerate those factors *after* normalizing the
spatial correction configuration, rather than enumerating
all relative linear maps between the corrections and B.

For this normalization and the maximum relaxation allowing
each correction site to choose its outer spatial lift
independently, the exact Walsh support sign screen eliminates
spatial affine ranks four and five. It leaves 5,504 signed
phase joins of rank six and 140 of rank seven, counted with
normalization redundancy. These are necessary local joins,
not valid paired half-rows or full candidates. Ten terms
with zero XOR still require a different relative-hull check.

Replays:
```sh
python3 rank-eight-d164-eleven-small-side.py
c++ -std=c++20 -O3 rank-eight-d164-ten-nonzero-xor-free-phase.cpp -o /tmp/ten-phase
/tmp/ten-phase
c++ -std=c++20 -O3 rank-eight-d166-six-corrections-one-paired.cpp -o /tmp/six-paired
for p in 1 2 3 4 5; do /tmp/six-paired "$p"; done
```
