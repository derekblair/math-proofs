# Remaining spectra have no distance-preserving column merge

At the nonpunctured thirteen-correction endpoint in [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4), translate the spectral support by its XOR. It is then a set of 27 distinct nonzero columns of an even binary [27,8,10] code of maximum weight 18. **Every two columns of a remaining candidate must lie together in the support of a weight-ten word.** In particular, no pair of columns can be merged by XOR while preserving minimum distance ten.

This is an exact necessary condition for the remaining nonpunctured case, not its exclusion. The full conjecture and the half-distance cap 160 are unchanged. The computation depends on a published code classification and is not verified end-to-end in Lean.

## Inverting every allowable merge

For distinct columns a,b, merge them by replacing them with c=a+b. A word's weight drops by exactly two if it evaluates to one on both a and b, and otherwise stays the same. The code remains even. If no weight-ten word sees both columns, the merged code has minimum distance at least ten, maximum weight at most 18, and dimension eight (all 255 nonzero linear forms still give nonzero words). Its minimum distance is exactly ten by optimality at length 26. It is either projective or has just one repeated nonzero column, c. All such parents are covered by [Table A6 of the published classification](https://www.mdpi.com/2227-7390/13/15/2491) and its [v2 generator dataset](https://zenodo.org/records/16419741).

The exact parser finds 35,323 parents of maximum weight at most 18, including 66 with one doubled column. To split c back into a and a+c, neither new column may already occur in the parent, and a doubled column must be the one split. No word may reach weight 20. Equivalently, a must annihilate all parent weight-18 directions whose evaluations at c vanish. The enumerator checks every such unordered split, retaining only codes of minimum weight ten. It also reconstructs all 255 literal word weights in every 131st eligible occurrence as a direct arithmetic check. The reported counts are split occurrences, not isomorphism classes.

## Why all split extensions fail

There are 3,573,978 eligible split occurrences. In every occurrence the weight-18 normals have rank **eight** and there are **at least sixteen** of them. These are exactly the nine-site normals under the even evaluation.

By the [local nine-site exclusion](RANK-EIGHT-D160-W13-PUNCTURED-EXCLUDED.md), every one of those normals would have to be a repeated correction-pair direction. The [repeated-direction census](RANK-EIGHT-D160-W13-PUNCTURED-NINE-LOW-PAIR.md) shows that correction ranks at most seven have repeated-direction span at most seven, and rank nine has repeated-direction span at most six. At correction rank eight the only full-rank repeated set has twelve normals (four independent binary two-planes). Thus an eight-dimensional set of at least sixteen nine-site normals cannot be covered in any correction rank. This proves the promised pair-cover condition for a remaining candidate.

## Replay

Compile both C++ sources in C++20 mode. Use the authors' v2 archive with SHA-256 `7b5afdec256045db9b614865aa50e3029f65ebed47f313510c18fcad13bc4d61`. Pipe the extracted member `MDPI_Optimal codes hulls_groups/GF_2/26_8_10_aut.2_m` through `classify-26-8-even-spectrum-merge-parents`, then `nonpunctured-even-merge-extension-all`. Compare with the included log. The dataset itself is not redistributed.
