# Equal odd-cell supports cannot occur at a rank-five ten-cut

In the 31-point minimum-ten case with rank-five short side, any signing with at most twelve ambient Walsh zeros modulo three has at most 22 nonzero short residues in the five-dimensional tangent coordinates. The [exact short profile](support-profile.cpp) therefore leaves only \(u=11,14,17,20\) and excludes \(u=23,26,29\). The excluded counts total 115,250 of 239,200 basis-normalized short signed rows; these are not affine orbit counts. This is a partial exclusion within [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), not a resolution of rank five or of the original problem.

## The three odd signed Walsh supports must coincide

Use the earlier [four-cell reduction and signed support counts](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-HIGH-SIGNED-SUPPORT.md). For a tangent frequency where the short residue is nonzero and any cell residue is nonzero, the invertible four-point Walsh transform yields at least one zero among the eight lifted residues. If \(u\ge23\), the four cell supports thus have union of size at most \(12+(32-u)\le21\). Each odd cell must have the size-16 support of a balanced polar-rank-two Boolean quadratic; the other odd-cell sizes are 22 and 28. The even cell has support size at least 12.

Two distinct size-16 quadratic masks with union at most 21 have symmetric difference exactly eight, hence intersection 12. For clarity, a nonzero quadratic on five bits cannot have weight between eight and twelve: the square of its signed sum is 32 times the signed sum of its normalized phase on its polar radical, and the latter is either zero or the radical size. Polar rank is even; the resulting nonconstant weights are 8, 12, 16, 20 and 24. Constant one has weight 32. Therefore the three odd supports, if not all equal, have one of these multiplicity histograms by number of odd cells containing a frequency:

| Configuration | zero cells | one | two | three |
|---|---:|---:|---:|---:|
| Exactly two supports equal | 12 | 4 | 4 | 12 |
| All distinct, union 20 | 12 | 0 | 12 | 8 |
| All distinct, union 21 | 11 | 3 | 9 | 9 |

The even-cell support adds one to the multiplicity at its sites. For final multiplicity \(k=0,1,2,3,4\), the lower contributions for nonzero short residue are \(0,4,2,3,1\); for zero short residue they are \(8,0,4,2,0\). Thus up to nine short zero positions can save four each at multiplicity one, then one each at multiplicities three and four. The [Lean checks](CutTenEqualFibres.lean) run every possible allocation of the even cell within the four bins, requiring even-cell size at least 12 and total union at most 21. Every unequal profile costs strictly more than twelve. The respective minimum bounds are 15, 27 and 24.

## Equal signed masks force impossible unsigned coefficients

In a size-16 odd-cell case the five spatial sites consist of a plane \(p+D\) and a singleton \(s\notin p+D\), with bent signs on the plane. The polar row space of the mask is the direction plane \(D\). On \(D^\perp\), the mask is the affine linear sign comparison of the plane transform and the singleton. Its linear term there is \(p+s\) modulo \(D\). Consequently equal masks force all three odd cells to have the same \(D\) and the same nonzero coset \(p+s+D\).

Each five-point cell has XOR \(s\). Translating it by \(s\) therefore normalizes it to the same unsigned set \(\{0\}\cup(d+D)\) in all three odd cells. The translations extend to an affine shear on the four cells (with the fourth translation then fixed), because arbitrary values at three distinct quotient points extend to an affine map on \(\mathbb F_2^2\). The shear fixes the short side and preserves ambient cut sizes. It does not change any signed frequency support.

The annihilator of \(D+\langle d\rangle\) in the five-dimensional frequency space has dimension two. On each of its three nonzero directions, all three odd-cell unsigned coefficients equal 5. The unweighted quotient lift of the opposite side is then \(15+W_6(y)\). Minimum cut ten implies it has absolute value at most eleven, so each of these three six-cell coefficients is at most \(-4\).

For two independent directions \(a,b\) spanning this annihilator, the four-character sum gives
\[
6+W_6(a)+W_6(b)+W_6(a+b)
=4\,\#\{x\text{ in the six-cell}:a\cdot x=b\cdot x=0\}\ge0.
\]
But the three coefficient bounds make the left side at most \(-6\). This contradiction excludes the equal-mask case. It also gives a shorter argument for the already excluded \(u=26,29\), without requiring their separate phase calculations.

Lean 4.34.1 verifies the finite allocation, character identity and last arithmetic contradiction; the ambient geometric reduction is written, not end-to-end formalized.
