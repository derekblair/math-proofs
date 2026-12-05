# Projections of a 31-point ten-cut

This is an unsigned geometric restriction in the rank-eight, weight-136, half-distance-158 reduction of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). The 10-point short side of a minimum ten-cut has affine tangent rank at least five. If its rank is five, the 21-point opposite side projects to four cells of sizes 5, 5, 5 and 6. Neither the rank-five case nor the original problem is excluded here.

Let \(U\) and \(V\) be the short and opposite Walsh coefficients in common seven-dimensional tangent coordinates. The two ambient hyperplane lifts of any nonconstant tangent direction give \(|U|+|V|\le31-2\cdot10=11\). A nonzero direction annihilating the short affine span gives \(|U|=10\), so the opposite coefficient is \(1\) or \(-1\).

If the annihilator had dimension at least three, choose three independent directions and project the opposite side to eight cells. The inverse coefficient numerators are \(21\) plus a signed sum of seven values of magnitude one. Integral counts must be 2 or 3. With total 21, these would have squared sum \(5\cdot9+3\cdot4=57\), but Parseval gives \((21^2+7)/8=56\). With two directions, inverse counts lie in \([18/4,24/4]\); they are 5 or 6 and sum to 21. The finite inverse checks on all 128 and eight sign assignments, respectively, agree in [Lean](CutTenProjection.lean).

## Rank five: a constraint on the strongest tangent frequencies

Arrange the three five-point cells first and the six-point cell last. A shear fixing the short side translates each of the first three cells to XOR zero: each has odd cardinality and values of an affine function on three distinct points of \(\mathbb F_2^2\) can be chosen independently. The translation of the fourth cell does not affect its XOR. Walsh values in the three five-point cells therefore belong to \(\{-3,1,5\}\), and those in the six-point cell are even.

For every tangent frequency of the five-dimensional short span with \(|U|=8\), the four Walsh lifts of the opposite cell values all have absolute value at most three. An exact 189-tuple check forces the first three cell values to equal one and the last to lie in \(\{-2,0,2\}\). The same check is proved by kernel reduction in [Lean](CutTenProjection.lean). The geometric normalization and reduction to these finite checks are a written proof, not an end-to-end Lean formalization.

A [scalar energy screen](rank5_energy.py) using only individual frequency tuple bounds and the total required squared mass does not exclude any of the 14,950 basis-normalized short choices. A stronger search must retain actual cell Walsh compatibility across different frequencies, not just the energy.

## Unsigned witness, and why it does not lift

The rank-five unsigned geometry is attainable. A [31-point witness](rank5-ambient.txt) has exactly ten points in the short side of the coordinate-128 cut, and that side spans the five low coordinates. Every ambient nonconstant normal gives two parts of at least ten. [Lean 4.34.1](CutTenRankFiveWitness.lean) checks all 255 normals, distinctness and the short basis. This rules out trying to exclude rank five using only the minimum-ten unsigned cut and affine-rank conditions.

This particular set has no signing satisfying the required twelve Walsh zeros modulo three. Fixing signs on nine affine-independent sites gives one representative of each affine character/sign orbit and does not change the number of zeros. In the [exact sign census](sign31.cpp) all 4,194,304 representatives were tested; the minimum zero count is 48, and none has twelve. The [histogram](sign31.log) and scalar spot checks are external integer verification, not Lean. Run **c++ -O3 -std=c++20 -mavx2 sign31.cpp -o sign31** and then **./sign31 < rank5-ambient.txt** on an AVX2 machine. The exclusion is for this witness only, not all possible 31-point supports.
