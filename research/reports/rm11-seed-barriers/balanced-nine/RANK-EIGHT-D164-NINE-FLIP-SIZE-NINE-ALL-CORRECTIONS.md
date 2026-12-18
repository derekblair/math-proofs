# Nine-site sides cannot carry all nine corrections

This narrows the nine-flip branch at half-distance 164 of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It does not close the branch. No Lean verification.

Nine corrections force all sites unpaired and the spectral hull
full rank. Normalize the signed affine basis to positive. The
ninth spectral point has support size e from two through seven
and either sign. Because A−3T≡2 modulo four, the XOR of the
spatial support fixes the XOR of correction locations; the
parity of the negative count n(y) is thus an affine character of
that slope. Its two possible constant terms and the pointwise
scalar palettes leave four normal forms. They all have positive
extra sign, with e=2,3 yielding spatial weight 87 and peak
A=−45, and e=4,5 yielding weight 81 and peak A=−39.

At the −45 peak every correction term is negative; at the
−39 peak exactly one term is positive. For any unpaired site
its correction sign must equal its nonzero centered inverse
sign. Thus choose the possible unique positive site explicitly
when present. The remaining subset consists only of eligible
negative terms at the peak. For each frequency displacement,
the cut is the set of terms whose character changes sign; the
palette gives the exact allowed selected counts in that cut,
taking the fixed positive term into account. The replay branches
over subsets of the required size. A cut with u unassigned
members and a global remaining quota n can add between
max(0,n−(unassigned−u)) and min(n,u) members. The replay
intersects that interval with the permitted counts, only
forcing terms when all feasible counts require including or
excluding the entire intersection or complement. It exhausts
both binary choices otherwise, and rechecks every cut on output.

For each admitted subset reconstruct the phase, require polar
rank six and impose the necessary sign pins. In the opposite
side the correction count is zero, spectral size is 16, and
the spatial weight is respectively 50 or 56. The
[opposite correlation identity](RANK-EIGHT-D164-NINE-FLIP-SIZE-EIGHT-EXCLUSION.md)
therefore requires correlation 28 or 24. The same forced
signs give the upper bound |Z∩supp W'|−|C∩supp W'|. All
candidates fail even this bound.

| e | Scalar rows | Rank-six rows | Sign-pin passes | Max opposite bound | Required |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1,352,160 | 1,121,760 | 84,960 | 24 | 28 |
| 3 | 1,352,160 | 1,121,760 | 84,960 | 24 | 28 |
| 4 | 4,095,180 | 3,227,580 | 346,680 | 22 | 24 |
| 5 | 4,095,180 | 3,227,580 | 346,680 | 22 | 24 |

```sh
python3 rank-eight-d164-nine-s9-k9-shapes.py
c++ -std=c++20 -O3 -Wall -Wextra -Werror rank-eight-d164-nine-s9-k9-cuts.cpp -o /tmp/nine-k9
/tmp/nine-k9
```
