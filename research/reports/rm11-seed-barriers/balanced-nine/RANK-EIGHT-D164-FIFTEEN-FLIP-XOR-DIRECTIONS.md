# Fifteen flips at d=164 must contain their own XOR

This is a necessary condition for the fifteen-flip
branch in the two remaining rank-eight profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It does not exclude that branch, and is not Lean-verified.

There are m=19 spectral sites. At a side of size at
most six, every occupied correction count at most ten
is excluded by the earlier small-side results, with
the same local sign and phase logic even for paired
sites. Counts that are odd or at most four cannot give
a proper spectral hull. For twelve terms the
[rank-five peak-join replay](RANK-EIGHT-D166-TWELVE-FLIP-EXCLUSION.md)
can be applied with up to three paired correction
sites. An occupied paired correction must have a=0,
rather than matching the inverse sign at an unpaired
site. It also requires nonzero W there, because both
bent-dual lifts have to give the specified sign. The new
replay uses these two conditions and allows up to three
such slots. There are still zero inverse-sign matches
among 21,504 scalar placements. All earlier filters
were independent of whether a site was paired.

Thus a side of size at most six uses exactly fourteen
correction sites. Their projected XOR must be zero;
otherwise the proper hull has rank six, which needs
at least seven spectral points. A side of size at most
five is already excluded by the [fourteen-term Walsh
moment](RANK-EIGHT-D166-FINAL-EXCLUSION.md). Therefore
every smaller-side weight in the 19-point affine
evaluation code is 6, 7, 8 or 9. The exact dual moments
allow 23 enumerators among 4,118 second-moment candidates.
Every allowed enumerator has at least 32 directions of
size six.

Let t be the XOR of the original 15-point flip set F.
For each fourteen-term side, pick a representative
original flip for each occupied correction location
(if paired, choose either of its two lifts). Exactly
one original flip p is omitted. The spatial quotient
along the pairing direction d takes t+p to the projected
XOR, which is zero. Thus either p=t or d=t+p.
If t were not a flip site, this would give at most 15
possible directions, contrary to the required 32.
Therefore t is in F. Moreover at least 18 of the small
directions use the projection of the same subset
F without t: there are at most 14 directions
d=t+p with p different from t.

Replays:
```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d166-twelve-zero-xor.cpp -o /tmp/twelve
/tmp/twelve 3
python3 rank-eight-d164-fifteen-flip-direction-replay.py
```
