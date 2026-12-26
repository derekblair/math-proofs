# Thirteen corrections require a nine-site spectral cut

In the thirteen-correction case at half-distance 160 of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), at least one spectral cut has a side of size nine. This excludes the no-nine subcase, not all thirteen-correction candidates. The proof combines exact local weight enumeration with a published classification of binary linear codes. It is not yet verified in Lean and does not change the overall distance bound.

## Anchor the halves at the total XOR

Let z be the XOR of the 27 spectral points. Translate the set by z, so its total XOR is zero. For a distinguished cut, use the zero side as A, the half containing z in the untranslated coordinates. Its size is odd; the opposite half B has even size, since the linear weight of the distinguished cut is even.

Fix a nonconstant linear form on the cut hyperplane. The two extensions agree on A and differ by complementing B. The two local weights have the same parity, because the sum of their evaluations on the entire translated set is even. The parity of the B weight is determined by its folded weight because B has even size. A has odd size, so this selects exactly one of its two folded orientations. Consequently the jointly feasible allocations of folded cut weights also specify an **unfolded linear weight distribution for A**, not just its affine distribution. Puncture its zero column when z is in the spectrum. The actual dimension-seven linear code then has nonnegative integer MacWilliams coefficients including odd indices, with no weight-one or weight-two word in the dual.

Apply this to each present cut size 10, 11, 12 and 13, assuming there is no nine-site cut. Both halves span their seven-dimensional affine hyperplanes because their sizes exceed the maximum absolute imbalance seven. The exact certificate uses the previous eight coupled profiles as input. Every allocation is nonnegative integral; for these sizes the equality system has one free integer column. The intersection leaves three full spectral profiles, all with z in the spectral support:

| Counts at smaller sizes 10, 11, 12, 13 |
| --- |
| (72, 83, 60, 40) |
| (76, 79, 48, 52) |
| (80, 75, 36, 64) |

An independent test recovers anchored orientations from 1,200 actual randomly generated point sets, including sets with and without z as a point.

## Published code census rules out the three profiles

Remove z after translation, deleting a zero column from the even linear evaluation code. It is a **projective binary [26,8,10] code**: dimension eight from the full affine span, length 26 after deleting zero, distinct nonzero columns, and minimum weight exactly ten from the profiles above. Every nonzero word has weight in {10,12,14,16}; the no-nine hypothesis puts all unpunctured weights between 10 and 17, and they are even.

Bouyuklieva and Dzhumalieva-Stoeva enumerate all 563,960 inequivalent binary [26,8,10] codes in [Table A6 of Optimal Linear Codes and Their Hulls](https://www.mdpi.com/2227-7390/13/15/2491). Their [version-2 dataset](https://zenodo.org/records/16419741) supplies the generator matrices. The replay checks the published archive digest, parses exactly 563,960 matrices, tests projectivity, and computes the weight distribution of each projective entry from its generator matrix. There are 562,848 projective entries. Their maximum weights are 18, 20, 22, and 24; **none has maximum weight at most 16**. The independent C++ replay uses Gray-code traversal and also matches the maximum weight against each source polynomial. Both replays give zero eligible entries. This relies on the published completeness of the classification, not on a new independent classification.

Therefore there is a nine-site cut. The earlier exact computations still require low-pair full-rank short directions, but this result alone does not guarantee that one of those low-pair directions is a nine-site cut. A nine-site cut may carry two or more pairs.

## Reproduce

Use the authors' v2 archive, MD5 `0b3d0597b4c4ccc1f67f1692f6c0bf37`, SHA-256 `7b5afdec256045db9b614865aa50e3029f65ebed47f313510c18fcad13bc4d61`. The external data are not copied into this repository. Run the three Python replay scripts for the anchored residual calculation, tests, and classification cross-check. For the independent C++ calculation, compile `classify-26-8-even-spectrum.cpp` in C++20 mode and pipe the archive member `MDPI_Optimal codes hulls_groups/GF_2/26_8_10_aut.2_m` to standard input.
