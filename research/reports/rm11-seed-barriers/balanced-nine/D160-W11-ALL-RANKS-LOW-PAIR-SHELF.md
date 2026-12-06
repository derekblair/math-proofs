# Eleven corrections: low-pair short directions at every original rank

For [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), eleven corrections are now the sole remaining case at half-distance 160. The following exact finite reduction gives an unpaired size-ten or size-eleven chart whenever the original correction rank is at most six, and excludes nine-site directions at rank nine. It does not close the eleven-correction case and is not checked in Lean.

Normalize one affine basis of the eleven original correction points to the zero point and coordinate vectors. Enumerate all choices of the other points in that rank's binary space. Every support is covered, but normalized presentations need not be inequivalent. Count the 55 pair directions by multiplicity; the calculation visits 462, 65,780, 395,010, 280,840, 30,381 and 502 supports at ranks four through nine, giving 2, 14, 19, 9, 4 and 2 distinct histograms. At ranks seven and eight the histograms and the downstream bounds agree with the earlier differently parameterized [relation-kernel calculation](RANK-EIGHT-D160-EVEN-SPECTRAL-SUBCODE.md).

Each nine-site direction consumes a distinct direction of multiplicity at least three. Thus a candidate with nine-side count c9 and short-side count t=c10+c11 has at least t minus the number of multiplicity-two-or-higher directions left after reserving c9 of them, charts with at most one pair. Separately, charging three per nine-side and two per ten/eleven-side gives 2z+o ≥ 3c9+2t−55, where z,o count the size-ten/eleven charts with zero and one pair. Furthermore at least t+c9 minus the total number of positive multiplicity directions have zero pairs. Combine these necessary conditions with the exact earlier 29-site affine/even-code profiles, Gauss sign constraint and size-eleven residual inequality. In the following minima "unpaired" means zero pairs and “low pair” means at most one. They are counts of size-ten or size-eleven directions.

| Original affine rank | Low pair, at least | Unpaired, at least | If the spectral XOR is not a site: unpaired, at least |
|---:|---:|---:|---:|
| 4 | 22 | 22 | 30 |
| 5 | 22 | 12 | 20 |
| 6 | 30 | 3 | 11 |
| 7 | 38 | 0 | 5 |
| 8 | 44 | 0 | 5 |
| 9 | 49 | 0 | 5 |

At ranks four and five the census additionally supplies at least 22 and 6 unpaired directions outside the original correction span, respectively: that span contains at most 2^r−1 nonzero directions, so at least c9+t−(2^r−1) of the short directions lie outside it, where pair multiplicity is zero. Rank nine permits only zero nine-sites. Independently, its even-subset relation kernel is one-dimensional: a repeated pair difference requires a weight-four relation, and that one relation can give three double directions but no triple direction.

The table is only a necessary reduction. In particular the zero entries do not assert existence of candidates having no unpaired chart. Run the C++20 census, then the Python spectral calculation in the same directory as the existing even-spectral-code and moment scripts:

```sh
g++ -O3 -std=c++20 w11-all-original-pair-profiles-1542.cpp -o /tmp/w11-all-pairs
/tmp/w11-all-pairs >w11-all-original-pair-profiles-1542.log
python3 w11-rank-all-spectral-1542.py
```
