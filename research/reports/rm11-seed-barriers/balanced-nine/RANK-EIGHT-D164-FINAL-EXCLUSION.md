# Both remaining rank-eight profiles require half-distance at most 162

This excludes half-distance 164 in both remaining quadratic-rank-eight
profiles of [Lou–Xu–Wang's balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4).
Together with the [previous cap 164](RANK-EIGHT-D166-FINAL-EXCLUSION.md)
and evenness of the half-distance, the new cap is 162.
This is not a solution of the full problem and is not Lean-verified.

At d=164 the ternary support count m and flip count w obey
m+w=34, with m odd and at least 15 by the
[rank-eight low-count argument](RANK-EIGHT-SMALL-LOW-EXCLUSION.md).
Thus w is an odd integer from 1 through 19. Previous branches
excluded
[17 and 19](RANK-EIGHT-D164-SEVENTEEN-NINETEEN-FLIP-EXCLUSION.md),
[13 and 15](RANK-EIGHT-D164-THIRTEEN-FIFTEEN-FLIP-EXCLUSION.md),
[11](RANK-EIGHT-D164-ELEVEN-FLIPS-EXCLUDED.md),
[9](RANK-EIGHT-D164-NINE-FLIPS-EXCLUDED.md),
[7](RANK-EIGHT-D164-SEVEN-FLIPS-EXCLUDED.md), and
[5](RANK-EIGHT-D164-FIVE-FLIPS-EXCLUDED.md).
Only w=1 and w=3 remain here.

## Exact normal forms for size twelve and thirteen

At both remaining counts, all spectral sides have affine rank
seven. A correction count at most four forces full rank.
The [three-flip reduction](RANK-EIGHT-D164-THREE-FLIP-TWELVE-SIDE-REDUCTION.md)
excludes all unpaired sides below twelve when w=3, and
all sides below ten even with pairing. For w=1 all sides are
unpaired, the earlier ten-site replay excludes k≤1, and the
[eleven-site palette census](RANK-EIGHT-D164-FIVE-FLIPS-EXCLUDED.md)
has no k≤1 entries. It also has the same earlier lower-size
obstructions, which are local for the actual correction count.
Thus at w=1 all sides have size at least twelve.

Normalize a signed affine basis to eight positive entries.
There are four or five extra columns, respectively. Use the
[explicit basis-exchange sieve](RANK-EIGHT-D164-ELEVEN-FLIPS-EXCLUDED.md)
with the same row/column order: order matrices by their row
integers, using the first column as the units bit. For a fixed
basis the minimizing column order is descending when the
columns are read top-down. A global minimum over all
ordered bases and extra point orders has nondecreasing row
integers; otherwise a row permutation followed by column
resorting reduces the score. Reject only if a genuine affine
basis exchange gives a lower score. A globally minimizing
representative for every support therefore passes, and all
extra signs are tried.

The scalar generator retains a signed row only when some
constant term of the negative-count parity satisfies its
scalar palette at every y. The linear part of this parity
is fixed by XOR of the centered spatial support. The size
twelve generator keeps 1,131 unsigned representatives and
tests 18,096 signed rows. The size thirteen generator keeps
13,201 unsigned representatives and tests 422,432 signed rows.
The exact cut search then chooses the unpaired correction
sites with the forced inverse signs and checks the signed
palette, the quadratic rank and the necessary Walsh pins.

## Three flips

For size twelve the opposite side has 19 spectral sites.
Use its corrected spatial energy 131−w_a+3(3−k), where
w_a is the small centered spatial weight and k is its
correction count. Apply the same correlation and radical-mean
tests as in the [seven-flip proof](RANK-EIGHT-D164-SEVEN-FLIPS-EXCLUDED.md).
The exact counts are:

| k | Scalar rows | Rank-six rows | Sign pins | Correlation passes | Mean passes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 92 | 92 | 56 | 38 | 0 |
| 2 | 1,700 | 1,156 | 706 | 56 | 0 |
| 3 | 18,914 | 13,995 | 7,775 | 1,776 | 0 |

Thus every unpaired direction has both sides of size at
least thirteen, and at most three directions are paired.
For the 31-point affine code, exact second and dual
Krawtchouk conditions with at most three smaller weights
in {10,11,12} give no weight enumerator.

## One flip

For the twelve- and thirteen-site searches the opposite side
has 21 and 20 spectral sites, respectively, and effective
weight 129−w_a+3(1−k). The exact preliminary sign-pin counts
are 56 in the twelve-site k=1 case, and 56 and 17 at
k=0 and 1 for size thirteen. In all three cases zero rows
pass even the opposite correlation budget. Hence both
sides have at least fourteen sites in all directions.
For the 33-point affine code, exact second and dual moments
again give no possible weight enumerator.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-s12-s13-small-corr-shapes.cpp -o /tmp/d164-shapes
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-s12-s13-small-corr-cuts.cpp -o /tmp/d164-cuts
/tmp/d164-shapes 4 3 > /tmp/d164-s12.in
/tmp/d164-shapes 5 1 > /tmp/d164-s13.in
/tmp/d164-cuts 4 3 19 < /tmp/d164-s12.in
/tmp/d164-cuts 4 1 21 < /tmp/d164-s12.in
/tmp/d164-cuts 5 1 20 < /tmp/d164-s13.in
python3 rank-eight-d164-final-code-moments.py
```
