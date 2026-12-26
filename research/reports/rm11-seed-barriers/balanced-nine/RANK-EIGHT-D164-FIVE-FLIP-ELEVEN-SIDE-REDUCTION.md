# Five flips at d=164 force 38 unpaired eleven-site directions

This narrows the five-flip branch of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
The branch remains open and is not Lean-verified.

With five flips any side is full rank: odd correction counts
exclude a proper hull and at most four corrections force full
rank by the low-rank phase argument. The earlier size bounds
give no side smaller than ten. In detail, the full-rank
eight-site palette and five-term exclusion apply with fewer
than seven corrections, while the
[nine-site spectrum screen](RANK-EIGHT-D164-NINE-FLIPS-EXCLUDED.md)
requires at least six.

In an unpaired direction, the
[ten-site cut search](RANK-EIGHT-D164-SEVEN-FLIPS-EXCLUDED.md)
covers the small side, using its counts k≤5. The Walsh
sign screen has no survivors at k≤4. For k=5 changing
the branch from seven flips to five changes the opposite
spectral size from 17 to 19 and removes the two opposite
corrections. For fixed small shape this raises the required
correlation by four. Therefore the only possible
shape/count rows are among the 14 previously surviving
k=5 entries. They have small spatial weight 83. With
five flips the opposite spatial weight is 50 and there
are no opposite corrections, so the required correlation
is 26. Each candidate passing this bound has margin two;
the opposite half therefore has exactly one misaligned
centered-zero site. Testing the paired means with spectral
size 19 for all such choices eliminates every row.
Ten sites can therefore occur only in a paired direction.

The full affine rank-eight support has 29 sites. At most ten
directions can contain a flip pair. Thus there are at most
ten ten-site directions. For the smaller weights 10 through
14, the exact second moment and dual Krawtchouk checks leave
132 possible enumerators under that condition. Each has at
least 48 directions with smaller side of size ten or eleven.
Subtract all at most ten paired directions: at least 38
unpaired directions have a side of size eleven.

The five-flip replay takes the same k=5 positive-budget
inputs produced in the previous proof, using its shell
recipe to generate /tmp/seven-positive.in:
```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-five-s10-cuts-means.cpp -o /tmp/five-means
awk '$5==5' /tmp/seven-positive.in | /tmp/five-means
python3 rank-eight-d164-five-eleven-moments.py
```
