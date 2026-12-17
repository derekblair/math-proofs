# An exact rank-eight dense algorithm for the exceptional L5 loop

The non-associative Latin square L5 singled out in [Majdoddin, Proposition 20.14(c)](https://arxiv.org/html/2610.17420v1#S20.SS5) is not one of the exceptional orbits reduced to edited ternary addition in Proposition 20.15. **For this separate predicate, exact dense coordinatewise witness search takes soft-O(n+8^d) time and working bits** for lists of size at most n and d=O(log n). At d≤log_5 n+O(1), the exponent is log_5 8≈1.29203. This is subquadratic whenever d≤(2−ε)log_8 n for fixed ε>0, without a structural input promise. It does not settle the unrestricted logarithmic-dimension question.

## An eight-term local product

Use zero-based labels and the five rows 01234, 10342, 24013, 32401, 43120 for L5. Let π swap labels 1 and 4 and fix the others. Compare L5 with the cyclic table
```
C(a,b) = π((a+π(b)) mod 5).
```
Its rows are 01234, 40312, 24103, 32041, 13420. The first row agrees. The remaining rows differ by one pair of columns each: (0,3), (2,3), (2,3), (0,2), respectively. Directly fixing each changed row gives four rank-one difference terms, but a cancellation saves one.

For input weights A_a,B_b let p=B_0−B_2 and q=B_2−B_3, and let R=e_1−e_4 and S=e_0−e_1 be length-five output vectors. The four row corrections are A_1(p+q)R, A_2 qS, −A_3 q(R+S), and −A_4 pR. Therefore the entire correction is
```
(A_1−A_4) p R + (A_1−A_3) q R + (A_2−A_3) q S .
```
These are three scalar bilinear products. The cyclic base table uses five scalar products after relabeling the second input and the output by π and applying ordinary Fourier transforms over Q(ζ_5). So the local tensor rank is at most eight. The [border-rank certificate](RANK.md) shows that eight is optimal for a single coordinate.

## Tensor powers and exact implementation

Use the same axis-by-axis contraction as the [rank-four edited ternary transform](../edited-ternary-rank-four/PROOF.md), now with eight coordinates per expanded axis and output dimension five. Forward maps create the five Fourier terms and the three displayed differences; multiply pointwise, then apply the output map. Work in Z[ζ_5], represented by four integer coefficients, and scale the inverse Fourier transform by five. The resulting arrays are exactly 5^d times the literal output counts. Arithmetic is over bounded-length integer vectors with O(d+log n) bit length, not floating point. Query the supplied C labels and recover a witness by halving A logarithmically many times; the Latin row property determines b once a and c are fixed.

The more general reason to examine such local ranks is that any row-permutation table of fixed size m can be decomposed by pairing its row slices. For each pair P,Q of permutation matrices, P^−1Q is diagonalizable over the fixed field containing the roots of unity for all its cycle lengths. In that basis the entire two-row pencil is a diagonal multiplication, using at most m scalar bilinear products. A remaining singleton row also needs at most m. This gives generic rank m ceil(m/2), versus the more economical eight above for L5. The generic bound alone already yields subquadratic dense-ambient performance for m≥3, not an arbitrary logarithmic-dimension bound.

Run `python verify.py`: it checks all 25 local products, 120 exact all-output/witness fixtures, and every output on complete cubes through dimension four. These are exact controls of the stated algorithm, not a speed benchmark, Lean proof, or resolution of the unrestricted setting. The particular cyclic comparison is a literal certificate; its search was exploratory and nothing depends on it being nearest.
