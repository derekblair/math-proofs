# Five flips are impossible at half-distance 164

This closes five flips in both remaining rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The remaining flip counts at d=164 are 1 and 3.
This is an exact computer-assisted proof, not Lean verification.

The [five-flip direction lemma](RANK-EIGHT-D164-FIVE-FLIP-ELEVEN-SIDE-REDUCTION.md)
requires at least 38 unpaired directions with an eleven-site
side, which must have affine rank seven. In one such direction
the opposite side has 18 spectral sites. If k corrections lie
on the eleven-site side of centered weight w, its opposite
has 5−k corrections and weight 133−w.

Enumerate a positive signed affine basis and three additional
distinct non-basis points. For each ordering of the additional
columns, sort the seven coordinate rows. This covers every
shape up to coordinate permutation. Try every additional sign.
As in the [ten-site search](RANK-EIGHT-D164-SEVEN-FLIPS-EXCLUDED.md),
the parity of the negative signed term count has fixed slope
from the support XOR. Allow both constant terms and test each
frequency against the scalar palette. This yields 6,702 signed
shape/count entries, with possible redundancy.

At each shape and k, select a k-subset of the centered
nonzero sites with their forced correction signs.
The exact cut search propagates both the total quota and
the negative counts at each frequency, exhausts the remaining
binary choices, and verifies the signed palette, quadratic
phase rank and necessary Walsh sign pins. Then use the
opposite effective energy w'+3k' and the correlation bound.
The corrected radical-mean search uses the same covariance
and loss rule as in the seven-flip proof, with a required
18 nonzero entries modulo three in the opposite spectrum.

| k | Scalar rows | Rank-six rows | Sign-pin passes | Opposite-budget passes |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 984 | 0 | 0 | 0 |
| 3 | 20,428 | 7,776 | 7,776 | 3,888 |
| 4 | 221,800 | 158,552 | 36,992 | 36,992 |
| 5 | 2,966,852 | 2,129,688 | 854,184 | 234,624 |

All 822 entries with an opposite-budget pass were independently
rerun with the radical-mean screen. It leaves zero passes in
every entry. Hence no required unpaired eleven-site direction
exists, excluding five flips.

```sh
python3 rank-eight-d164-five-s11-shapes.py > /tmp/five-s11.in
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-five-s11-cuts.cpp -o /tmp/five-cuts
/tmp/five-cuts < /tmp/five-s11.in > /tmp/five-s11.out
grep -v 'budget=0$' /tmp/five-s11.out | sed -E 's/ k=/ /;s/ w=.*$//' > /tmp/five-s11-positive.in
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-five-s11-cuts-means.cpp -o /tmp/five-means
/tmp/five-means < /tmp/five-s11-positive.in
```
