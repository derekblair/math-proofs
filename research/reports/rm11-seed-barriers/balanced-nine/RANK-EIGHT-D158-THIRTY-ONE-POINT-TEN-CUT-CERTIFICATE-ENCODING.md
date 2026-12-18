# A certificate-oriented encoding for the six remaining short orbits

This note encodes the opposite-side search for the six short orbits in the 31-point rank-five minimum-ten case. The encoding replay includes positive and negative controls. It does **not** contain an UNSAT certificate for any of the six full searches.

## Geometry and gauge

Write each spatial point as a five-dimensional tangent coordinate and a three-dimensional quotient label. The short ten-point side has quotient label zero. The opposite side uses four labels in an affine plane not through zero, with sizes 5, 5, 5, 6. Number the three odd cells first. Any three of the four labels are linearly independent: the sum of two is in the parallel linear plane, while each label is outside that plane. Thus a shear, linear in the quotient and fixing the short side, translates the first three farther cells independently. Translate each odd cell by the XOR of its five sites to make its XOR zero. The shift in the even cell is determined by the linear extension. Separately choose a quotient character to make each of the first three cells have at most two negative signs; this also leaves the short side fixed.

Let $U_y$ denote the unsigned short Walsh coefficient and $A_i(y)$ the four unsigned cell coefficients. At every nonzero tangent frequency $y$, and for all four quotient characters $q$, the cut condition is
[
  |H_4(A(y))_q| le 11-|U_y|.
]
At $y=0$ the fixed sizes already give $(21,-1,-1,1)$ up to labelling of the nonconstant characters, which supplies the unsigned restriction for the nonzero pure quotient directions. The XOR-zero odd cells admit only the unsigned values $-3,1,5$. The even cell admits $-6,-4,-2,0,2,4,6$. The finite comparator table rejects exactly the tuples that violate the displayed bound.

Write $B_i(y)$ for the signed cell transform reduced modulo three and $S_y$ for the signed short transform. In the eight lifts of $y$ the zero count is the number of $S_ypm H_4(B(y))_q$ equal to zero in the field. When $S_y=0$, a zero among the four quotient coefficients adds two; otherwise each nonzero quotient coefficient adds one. All 32 frequencies contribute to the bound of twelve.

## Original signed/unsigned propagation rule

If a cell of size $m$ has $k$ negative sites, an unsigned coefficient $u$ has $h=(m-u)/2$ sites where the character is negative. Write $r$ for the number of negative sites among those $h$. Then
[
  max(0,k-(m-h))le rlemin(k,h),qquad
  B_i(y)equiv u-2k+4rpmod3.
]
The encoder uses these ranges as redundant, local implications. The constraints do not replace consistency of full opposite cells across frequencies. Every variable for a spatial site encodes either absence, a positive site, or a negative site. Integer Walsh butterflies operate modulo 64; the outputs and intermediate actual unsigned magnitudes are at most 21, so this signed representation has no ambiguity. The ternary Walsh butterflies keep both nonzero value indicators. Finite addition, signed checks and bounded counts are reduced to Boolean gates with defining clauses.

The [CNF generator](short-extension-cnf.py) emits DIMACS. The [independent control script](short-extension-fixed-control.py) checks direct scalar Walsh sums and checks the resulting fixed formulas by exact unit propagation, with no SAT solver. Four signings on a feasible unsigned geometry give zero counts 93, 69, 108, 87. For each signing, the correct cap is accepted and the cap one smaller rejected.

```sh
python3 short-extension-fixed-control.py
python3 short-extension-cnf.py 0003033f 0 case.cnf --xor-normal --sign-count
```

[Lean 4.34.1](CutTenSignedUnsigned.lean) verifies the signed/unsigned overlap bounds, the per-pair ternary zero count, and the complete list of ten unsigned tuples at short magnitude six. For the last check, odd coefficients are indexed as -3,1,5 and even coefficients as -6,-4,-2,0,2,4,6. The four exact signed transforms admit either all three odd coefficients equal to 1 and even coefficient in {-4,-2,0,2}, or exactly one odd -3 and the even coefficient in {0,2}. The [compiler output](CutTenSignedUnsigned.lean.log) shows only standard axioms. These statements do not formalize the complete generator or its link to the ambient problem.

Unverified: exclusion of the six full cases, a complete refutation trace, end-to-end Lean formalization, and the other branches of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
