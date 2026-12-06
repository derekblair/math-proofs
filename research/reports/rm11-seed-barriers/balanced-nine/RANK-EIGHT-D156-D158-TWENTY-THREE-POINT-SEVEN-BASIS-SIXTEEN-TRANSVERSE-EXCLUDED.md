# A rank-six seven-cut with sixteen corrections cannot have a transverse radical

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a seven-point short side of affine rank six with sixteen corrections must have an interior phase radical. This is true at both remaining distances. The interior two-positive cases are not settled here. The following is a written reduction with exact finite replays, not Lean verification.

The [all-negative proof](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-SIXTEEN-ALLNEG-EXCLUDED.md) excludes the wholly negative mode. In the remaining mode the centered peak has T=−12, so there are two positive corrections. For a transverse radical put the support half at high bit zero and write B for its number of sites and t for its number of positive signs. The mate palette forces B−2t to be 3 or 7. The [three- and five-site proof](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-SIXTEEN-TWOPOS-THREE-FIVE-EXCLUDED.md) handles the two smallest cases. These leave (B,t) = (7,0), (7,2), (9,1), (11,2).

Fix the signed ordinary row first. Its low XOR is zero; its weights and signs must agree with the centered short row. For (7,0), the two positive ordinary positions are determined by the XOR of the seven negative sites: the eight F-positive locations have pairwise distinct pair sums. There are 2,947,560 signed ordinary rows before the paired scalar screen, which leaves 182,070 rows and 45 exact coordinate-permutation orbits. For (9,1), the six negative sites similarly determine the positive location. There are 203,350 rows, 45,360 paired scalar passes and 15 orbits.

For (7,2) and (11,2), the ordinary positions are all negative, with size nine and five respectively. Here signed support coefficients obey the same necessary lattice as in the earlier all-negative searches: low XOR zero fixes the residue of U modulo four, and adding two positive signs changes U(0) by four. Thus the prior exact ordinary pair screens remain necessary at every frequency. They give 26 and one ordinary orbit representatives respectively. This is only a filter: the new search fixes the actual two positive signs on the support half and rechecks the exact scalar equations.

For each signed ordinary representative, place the remaining positive support sites up to its stabilizer and complete the negative support positions. The completion enforces the low XOR, the two scalar values per frequency pair, quadratic rank six, and all signed pins. Its final opposite checks are:

| B | t | Local charts | Local pins | Budget 20 tests | Budget 23 tests |
|---:|---:|---:|---:|---:|---:|
| 7 | 0 | 45 | 4,996 | 1,324 | 10,067 |
| 7 | 2 | 8,013 | 6,712 | 696 | 10,839 |
| 9 | 1 | 317 | 6,563 | 381 | 9,714 |
| 11 | 2 | 214 | 1,011 | 178 | 1,644 |

Every test has zero survivors. Decode and unpack [the replay](w136-m23-min7-r6-k16-twopos-trans-complete-2235.tar.gz.b64) and run `bash replay.sh` with Python 3 and a C++20 compiler.
