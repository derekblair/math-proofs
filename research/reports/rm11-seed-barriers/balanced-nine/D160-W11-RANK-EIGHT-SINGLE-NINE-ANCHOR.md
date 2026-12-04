# Rank eight with one nine-site cut leaves 21 anchored profiles

At half-distance 160 for [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), the eleven-correction branch at original affine rank eight with exactly one nine-site spectral cut has **at most 21 necessary folded spectral weight profiles** after the checks below. This is an exact computational reduction, not Lean verification or closure of rank eight. The earlier [no-nine reduction](D160-W11-RANK-EIGHT-LOW-PAIR-TEN-SHELF.md) leaves ten other profiles.

## The full-rank ten-site shelf with one permitted nine

The one-nine geometry in the preceding reduction forces a full-rank ten-site chart with at most one correction pair when the number of tens reaches 10, 6, or 4 according as the affine rank of the nine-site side is 5, 6, or 7. In this chart the ambient lower bound is nine, not ten. Across each tangent direction that preserves the Walsh phase's radical halves, a 5/5 split of the ten-side would consume two nine-site cuts if it violated the stronger minimum ten. That is impossible. For other splits, each violation of minimum ten consumes at least one nine-site cut, so at most one such tangent direction can be forced to violate it. Tangent directions with fewer than three possible projected correction pairs still require minimum ten. Directions not seen by the radical occupancy check are left relaxed.

With those weaker requirements, all 54 signed full-rank ten-site groups again terminate with zero opposite completions. The ledger happens to match the no-nine replay's 69,888 zero-pair and 69,635 one-pair budgets: those counts precede the opposite search and alone would not establish this result. The replay independently tests the relaxed opposite requirements.

## The anchored nine-side residual

Let A be the unique nine-site side and B the other twenty sites. The translated spectral total XOR is zero, and is in A's ambient half because the even evaluation of the cutting form has weight 20. If A has affine rank (r), the (7-r) dimensional space of tangent forms constant on A splits B uniformly, so (rge5). Each nonzero such tangent form produces two deficient ten-site cuts. Hence there are at least (2(2^{7-r}-1)) tens. If the full-rank low-pair ten shelf is unavailable, at most three further tens are allowed by the repeated-direction argument. This gives tight profile ranges to test, not existence claims.

Normalize each affine basis of A and enumerate its other sites. There are 2,600, 1,596 and 120 normalized presentations at ranks 5, 6 and 7. For each, vary the position of the anchored origin inside the affine span and, where possible, outside it. This gives 41, 49 and 22 distinct local linear weight histograms. Independently, the twenty-site half has 152 folded affine histograms from the moment and dual-integrality conditions.

For a tangent direction write (q) for its folded weight on B and (j) for its folded weight on A. Its two lifts have smaller sides (min(q+j,29-q-j)) and (min(q+9-j,20-q+j)), both at least ten. B is even-length, so either orientation of B has parity (qmod 2). The actual linear weight in A is (j) if its parity agrees with (q), otherwise (9-j), because both lifts have even spectral weight. These linear incidence constraints connect the global folded profile to the exact anchored A histogram and the folded B histogram. The integer check enumerates the single free column; no approximate solver is used.

| Affine rank of the nine-side | Coarse compatible profiles before local anchoring | After local anchoring |
|---:|---:|---:|
| 5 | 28 | 11 |
| 6 | 21 | 9 |
| 7 | 19 | 4 |

There are 21 distinct profiles in the union: 19 nonpunctured and two punctured.

## Additional check: affine-independent projected correction sites

Separately, suppose the local chart has exactly three collapsed pairs and its eight distinct projected correction sites are affinely independent. Then any visible subset of (kle8) sites is affine independent. If a uniform constant bit is appended to the seven-dimensional evaluation, all (k) evaluations are jointly uniform, so the absolute Walsh histogram of the signed correction subset is the absolute binomial histogram. The scalar palette and opposite radical capacity, with this histogram test, leave only eight signed chart-and-(k) groups. Every group terminates before a surviving opposite mean budget. This excludes **the affine-independent projection slice**, not the projections of smaller rank. In particular one must not assume the original rank-eight support necessarily has local projected rank seven after both projections.

Decode [the replay bundle](w11-rank8-one-nine-1712.tar.gz.b64), unpack and run `bash replay.sh` with C++20 and Python 3. It reproduces the anchored reductions, the 54-group bank under the one-nine relaxation, and the eight affine-independent projection checks.
