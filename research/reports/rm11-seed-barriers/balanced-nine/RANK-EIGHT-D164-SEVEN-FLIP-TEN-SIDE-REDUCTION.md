# Seven flips at d=164 force 27 unpaired ten-site directions

This reduces the seven-flip case of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It does not close the branch and is not Lean-verified.

The local [size-eight analysis](RANK-EIGHT-D164-ELEVEN-FLIP-SMALL-SIDE-REDUCTION.md)
rules out all sides below eight. At size eight, the
deficient case would need ten corrections, and the
full-rank case would need at least seven. With seven
corrections it would require two occupied paired sites,
impossible with only seven original flips. Thus all
sides have size at least nine.

For size nine, the [full-rank spectrum check](RANK-EIGHT-D164-NINE-FLIPS-EXCLUDED.md)
allows only two correction counts at or below seven.
Six corrections have zero necessary Walsh sign matches
in the full-rank shapes, a local test allowing up to
one occupied paired site. This covers all possibilities
with seven flips and six corrections. Seven corrections
require a completely unpaired direction. The two possible
full-rank normalizations both have small spatial weight 81.
The opposite correction count is zero, so its spatial
weight is 128+7−81=54 and spectral size is 18. This requires
opposite correlation 24 by the
[paired-Walsh identity](RANK-EIGHT-D164-NINE-FLIP-SIZE-EIGHT-EXCLUSION.md).
The adapted exact replay has 24,480 Walsh sign-pin passes
in each of the two normalized shapes, all with opposite
correlation bounded above by 12. Neither shape survives.

For deficient size nine the only possible correction count
is six: even parity is necessary where A vanishes, and
at most four terms force full rank. The [free-phase screen](RANK-EIGHT-D164-NINE-FLIP-DEFICIENT-NONZERO-XOR.md)
excludes nonzero correction XOR. Zero XOR gives a six-point
circuit; the [local six-circuit argument](RANK-EIGHT-D166-SIX-FLIP-CIRCUIT-EXCLUSION.md)
rules out deficient sides of size nine without requiring
any inverse sign agreements. This also permits pairing.
Thus both sides have size at least ten in every direction.

The 27-point affine support has full rank eight. The only
smaller weights of its nonconstant affine words are now
10 through 13. Exact second moment and dual Krawtchouk
conditions leave 27 enumerators, with at least 48 ten-site
directions each. At most 21 directions can collapse even
one pair of seven flips, so at least 27 of the ten-site
directions are completely unpaired. This isolates the next
local problem without needing to join any paired sites.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-seven-s9-k7.cpp -o /tmp/seven-nine
/tmp/seven-nine
python3 rank-eight-d164-seven-moments.py
```
