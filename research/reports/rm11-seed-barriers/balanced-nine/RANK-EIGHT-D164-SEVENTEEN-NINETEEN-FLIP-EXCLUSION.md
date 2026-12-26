# Seventeen and nineteen flips are impossible at d=164

This excludes the two largest flip counts at half-distance
164 in both remaining rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
At this distance the remaining counts are the odd values
from 1 through 15. No complete solution or Lean proof is
claimed.

Now z=92 and m+w=34. If w=17 then m=17, and if w=19 then
m=15. The elementary code replay shows that there is a
spectral side of size at most five and at most four
respectively. These are the no-exception cases of the
[short-code calculation at d=166](RANK-EIGHT-D166-FINAL-EXCLUSION.md).
On that side use the same half-row equation
2A−6T=σb, b in {12,−4,−20,−36}. The hull dimensions are
at most four and three respectively.

All correction counts at most 14 are handled by the
d=166 small-side arguments; the cases 6, 8, 10 and 12
use only the projected configurations and phase signs
at these small sizes, not the total flip count. Odd
correction counts cannot occur on a deficient side.
A nonzero projected XOR at any even correction count
places all the zeros of A on one affine half and is
therefore incompatible with these small hulls.

## Sixteen correction terms at side size at most five

The only additional case for w=17 is k=16. For zero XOR
the rank-at-most-four hull forces q=q0, and the signed
Walsh moment at d=166 applies unchanged: there are at
most two |T|≥10 sites, |A|≤24 away from them, and
|A|≤48 everywhere. The earlier argument excludes
side size at most four. At size five, a rank-four
basis has peak 72 after lifting. In rank three a
basis plus one extra point gives normalized peak at
least four for either extra sign and either possible
extra-point weight, hence lifted peak at least 64.
Lower ranks were already excluded by divisibility
and Parseval. Thus no side of size at most five is
possible, excluding w=17.

## Eighteen correction terms at side size at most four

For w=19 the only new case is k=18. With zero XOR, let
n count the negative signed-character terms. It is
even. Then q0=1+bit1(n), a quadratic phase modulo two,
gives the sign of σ where A=0. Since the hull has
codimension at least four, q=q0 everywhere. At the
possible magnitudes 2,6,10,14,18 of T the values
of σT are −2,6,−10,14,−18 respectively.

Let a_j count the frequencies of magnitude j and let
B_count count the occupied correction sites in the support
of the seven-dimensional Walsh row of σ. Exactly as at
d=166, a correction there must match the Walsh sign even
if paired. Parseval gives
```
a6 + 3 a10 + 6 a14 + 10 a18 = 4k−16,
B_count = 2k−24 − 2(a10+a14) − 6a18.
```
The same radical argument gives B_count≥4: rank six of
the correction affine span would force B_count=k, exceeding
the displayed bound, and in affine rank seven the occupied
subset of the Walsh hyperplane has zero XOR, so positive
even B_count cannot be two. Thus a18≤1 and
a10+a14+3a18≤4. The palette bounds |A| by 24 away from
extreme sites, 48 at |T|=10 or 14, and 72 at |T|=18.

A rank-zero side gives a coefficient of magnitude 128.
A rank-one basis needs magnitude 64 at two points,
requiring at least two magnitude-18 sites, impossible.
For rank two, the size-three affine basis has normalized
peak three and lifted peak 96. A size-four affine plane
has just two signed normalization types. One requires
magnitude 64 at four sites, impossible. In the other the
normalized coefficients are all +1, so A's centered
spatial inverse is supported on an affine five-flat:
before lifting, the inverse is a single spike in two
dimensions. All unpaired occupied correction sites must
be on that five-flat. Since k=18 from 19 flips leaves
room for at most one paired site, the correction sites
then span at most dimension six, already ruled out by
the signed Walsh moment.

The only remaining small side would have affine rank
three, hence size exactly four. The opposite spectral
side has size eleven. Each unpaired flip contributes a
correction to exactly one side; the same is true of
a paired location because its two corrections are the
sum and the difference of its two signs, divided by
two. Therefore the other side has at most one correction.
The [zero-correction replay](RANK-EIGHT-D166-ZERO-FLIP-EXCLUSION.md)
and the [one-correction size-eleven replay](RANK-EIGHT-D170-FLAT-FLIP-EXCLUSION.md)
exclude it. This finishes w=19.

```sh
python3 rank-eight-d164-high-flip-replay.py
```
