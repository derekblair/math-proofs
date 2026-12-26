# A binary self-complementary [43,9] code has minimum distance at most 17

This is a written proof, with no assumption of distinct generator columns. It gives an upper bound of seventeen on the minimum cut in the 43-point branch of the rank-eight, weight-136 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It does not exclude the entire branch, and it is not Lean verification. For comparison, the [code table and construction of Kohnert](https://www.codetables.de/BKLC/BKLC.php?k=9&n=43&q=2) give distance 18 without the self-complementarity condition. No priority claim is made.

Suppose a binary linear [43,9] code contains the all-ones word and has minimum distance at least 18. The code E of its even-weight words has dimension eight, and every nonzero word of E has weight in {18,20,22,24}, since the complement is also a nonzero word of the full code.

Take any 9-row generator matrix for the full code, and let D be the number of unordered pairs of equal columns. There are no zero columns because the code contains all ones. The even code is the kernel of parity, whose defining vector in the generator coordinates is the sum of the columns. Let z be the number of columns which are identically zero as linear functions on E. Each such column is the defining vector of parity, since the annihilator of E is one-dimensional. Consequently D≥binom(z,2), and z−D≤1.

Here are the two exact moments on E, writing e for the word weight. Each of the 43−z nonzero coordinate functions takes value one 128 times, so Σe=128(43−z). The sum of (43−2e)^2 is 256(43+2D): on the full code it is twice that by character orthogonality, with one diagonal term per column and two terms for every equal pair; then use complement symmetry to halve the sum.

Let p count the words of E of weights 20 or 22. For each of the four possible nonzero weights,

`(43−2e)^2 = 121−4e−32·1_{e∈{20,22}}.`

Sum over the 255 nonzero words, subtracting the zero word's contribution 43² from the second moment. This gives p=16(z−D)−10. Since p≥0 and z−D≤1 are integers, p=6.

But the indicator of those two weights is the third binary digit of e, measured from the least significant digit. It is binom(e,4) modulo 2, and so is the sum, over 4-subsets of distinct coordinate indices, of products of their coordinate bits. On E this is a Boolean polynomial of degree at most four in eight variables. Any nonzero Boolean polynomial of degree at most r on n variables has weight at least 2^(n−r): split into its two restrictions in the last variable; if the restrictions differ their difference has degree at most r−1, and otherwise the nonzero restriction is counted twice. Induction gives the bound. Here a nonzero polynomial must have weight at least 16, contradicting p=6.

For a 43-point set of affine rank eight, the affine evaluation code has dimension nine, contains all ones, and its minimum nonzero weight is the smallest side of a nonconstant affine cut. Thus every such set has a cut of size at most seventeen. This removes the final possible minimum size eighteen from the 43-point distance-158 branch without a local size-eighteen census.
