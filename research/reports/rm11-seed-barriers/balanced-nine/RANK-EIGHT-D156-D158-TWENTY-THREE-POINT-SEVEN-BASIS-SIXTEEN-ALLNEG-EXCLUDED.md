# The sixteen-correction affine-basis seven-cut needs two positive corrections

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), a seven-site short cut of affine rank six cannot have sixteen corrections all aligned negatively at its centered peak. The argument works at both distances. With exactly sixteen corrections, the centered peak now forces two positive corrections. Other correction counts and the original conjecture remain open. This is a written reduction with exact finite replays, not a Lean theorem.

The [transverse proof](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-SIXTEEN-ALLNEG-TRANSVERSE-EXCLUDED.md) covers both transverse support counts. For an interior radical z, use the symmetry on seven coordinates. Low character weights 1 and 2, 3 and 4, and 5 and 6 correspond to even subsets of respective sizes 2, 4 and 6 of the seven coordinates. Representatives are z=1, 7 and 31. The support bit h determines the mate sign factor (−1)^h. For B support-half sites, the centered mate palette contains

    −(−1)^h A(z) + 3(16−2B).

Both corrections' half counts are even: the low XOR on each half is zero and the half with bit one then has even size. Both high XORs follow from the ordinary polar identity: the support high XOR is 1−h and the ordinary high XOR is h. The exact mate palette gives only these rows:

| z | h | B |
|---:|---:|---|
| 1 | 0 | 4, 8 |
| 1 | 1 | 10, 14 |
| 7 | 0 | 8, 12 |
| 7 | 1 | 6, 10 |
| 31 | 0 | 8 |
| 31 | 1 | 10 |

The [four-site proof](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-SEVEN-BASIS-SIXTEEN-ALLNEG-FOUR-INTERIOR-EXCLUDED.md) covers B=4. The opposite capacity bound is 12+4p at budget 20 and 4+4p at budget 23, where p is the number of collapsed pairs. The B=6 and (z,h,B)=(31,0,8) rows have capacities 8 and 4 respectively, so only budget 23 remains for them, with p≤1 and p=0 respectively.

## Local shapes and terminal counts

For B=6 fix the support side. Its low multiset is either a six-point affine circuit or one doubled cell and four singles forming an affine plane. Three doubled cells have the wrong high XOR. Normalize the highs by affine shears: all zero on the six-circuit, or odd parity at the last singleton in the plane case, with the double kept intact. This gives 81 low symmetry representatives from 5,680 capacity rows, 58 of which pass the paired scalar filter.

For B=8 fix the support side again. The low labels have zero, one or two doubled cells. Three doubles would leave two distinct singles with nonzero XOR; four doubles give the wrong high XOR. The singleton high patterns are quotiented by the actual affine evaluation code and by exact low set stabilizers. For z=1,7,31 this gives 565, 1,316 and 14 fully compatible charts respectively.

For B=10 and 12 fix the smaller ordinary side. For six ordinary sites the low patterns are a six-circuit, a double and an affine plane, or three doubles. Normalize the highs by the required high XOR and affine shears, keeping all signed sites negative. For four ordinary sites the low pattern is two doubled cells or four sites on an affine plane; the high parity is even. The resulting scalar-compatible ordinary chart counts are six at B=10 and two at B=12.

For B=14 the two ordinary sites are x and x+e, since their XOR is the high vector e. They are on the low bit-zero half for z=1 and their low weight is three or four. Choose a unit frequency y outside z on which x vanishes. Both A(y) and A(y+z) are 18, and the ordinary Walsh sum at y is −2. The two raw scalar terms then sum to 48 regardless of the support transform. Their palette signs are opposite (h=1), so their sum is a difference of two values in {6,−2,−10,−18} and has magnitude at most 24. This is impossible.

For every finite chart, the exact local replay imposes total XOR, both scalar entries of every radical pair, rank six for the sign phase, the support half and the negative pins. It then applies the exact opposite-mean test. At B=10 and 12 the distance-156 means are checked after explicit stabilizer orbit reduction, with closure verified. Results:

| B, scope | Local pin rows | Budget-20 tests | Budget-23 tests |
|---|---:|---:|---:|
| 6 | 3,952 | impossible by capacity | 5,888 |
| 8, z=1 or 7 | 11,544 | 7,136 | 28,592 |
| 8, z=31 | 496 | impossible by capacity | 496 |
| 10 | 15,696 | 25,344 | 2,436 |
| 12 | 13,824 | 16,128 | 456 |

All mean tests have zero survivors. The 554 tests at B=10 and z=31 use exact acceleration: signed first and second moment bounds, pairwise cut-count domains from the four intersections of two cuts, and meet-in-the-middle enumeration. The enumeration uses every feasible split cardinality; it checks candidate unions against all 64 cut domains and the unchanged exact leaf test. The simpler search independently repeated all 554 tests for this last scope and found no survivor.

At the centered short peak A=−54, sixteen corrections leave only T=−16 and T=−12 compatible with the two signed palettes. The first has been excluded above; the second gives exactly two positively aligned corrections. Even in the two-positive mode B=2 is impossible. The mate forces (z,h)=(1,0) with one positive on support, or (7,1) with none. At h=1 the support XOR is zero, impossible for two distinct sites. At h=0 the support XOR is e, so the two opposite signs occur above the same low point and both must be on centered zero sites, giving p≥2. The opposite capacity is 6, below even the softer bound 4+4p.

Decode and unpack [the source replay](w136-m23-min7-r6-k16-allneg-interior-2226.tar.gz.b64), then run `bash replay.sh` with Node.js, Python 3 and a C++20 compiler. The two-positive case is not covered.
