# Deviation twenty is excluded for rank six, weight 144

This is an exact finite exclusion of one deviation in
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897).
It is not Lean verification and does not exclude the entire
rank-six weight-144 residue profile.

The [high-flip replay](RANK-SIX-WEIGHT144-DEVIATION20-HIGH-FLIPS.md)
covers six through ten flips. The
[middle-flip proof](RANK-SIX-WEIGHT144-DEVIATION20-MID-FLIPS.md)
covers three through five, with the same scalar and row methods
also closing zero flips in both possible ranks and one or two
flips in affine rank five. The only outstanding scalar banks
were affine rank six, one and two flips:

| Flips | (m,q) | Ordered means | Affine mean orbits |
|---:|---:|---:|---:|
| 1 | (16,16) | 1 | 1 |
| 1 | (20,19) | 10 | 5 |
| 1 | (24,19) | 3 | 1 |
| 2 | (20,18) | 18 | 5 |
| 2 | (24,18) | 2 | 1 |
| 2 | (24,24) | 128 | 2 |

Here m counts low entries and q compulsory ternary directions.
For surplus at most four, the exact signed row and triple
check excludes every orbit. The two remaining cases are
(1,24,19) with surplus five and (2,24,18) with surplus six.
Generate every magnitude profile up to floor((m-q)/2) exterior
tags, because any tagged sector uses at least two surplus lows.
Group rows by their complete magnitude histogram on each
mean type and by their weight. Test these grouped rows with
the exact total weight 118-m/2-2w and the exact sector menus,
keeping the global surplus count. The former bank has five
classes and the latter six; neither has even a compatible
aggregate triple, so actual position compatibility is impossible.

Run **python3 rank-six-144-t20-high-flips.py** and
**python3 rank-six-144-t20-complete.py** with C++20
(optional CXXFLAGS=-march=native). The second runs the
accelerated scalar census and all lower-flip exact checks.
