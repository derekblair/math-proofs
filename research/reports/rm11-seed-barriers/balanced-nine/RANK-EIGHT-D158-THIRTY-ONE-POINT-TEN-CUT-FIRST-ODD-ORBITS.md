# Exact first-cell orbit reduction and pairwise distance bounds

This extends the [six short representatives](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-SIX-SHORT-ORBITS.md) for the five-dimensional, 31-point minimum-ten case. For each fixed short signing, symmetries of that short signing identify candidates for the first five-site opposite cell. The result is **7,226** first-cell cases, including only **495** across the two short support-11 cases. Opposite-side extensions have not been excluded.

| Short support / negative mask | Signed affine stabilizers | Distinct actions on the first cell | Unsigned first-cell supports after screening | First signed-cell orbits |
|---|---:|---:|---:|---:|
| 0003033f / 00000000 | 3,840 | 1,920 | 4,998 | 199 |
| 000f8117 / 00008000 | 1,008 | 1,008 | 5,488 | 296 |
| 0003035f / 00020200 | 64 | 64 | 5,495 | 2,678 |
| 0003059f / 00000080 | 64 | 64 | 5,495 | 2,128 |
| 00031557 / 00001440 | 144 | 144 | 5,488 | 1,187 |
| 00178117 / 00008000 | 384 | 384 | 6,020 | 738 |

## The action and exact census

Normalize the XOR of each odd opposite cell to zero and its negative sign count to at most two, using the independent translations and quotient characters described in the [certificate encoding](RANK-EIGHT-D158-THIRTY-ONE-POINT-TEN-CUT-CERTIFICATE-ENCODING.md). There are 6,293 five-site supports with XOR zero, and 16 permitted signings of each. A nonzero tangent direction at which the unsigned short coefficient has magnitude at least six cannot have odd unsigned coefficient five: at magnitude six the [Lean check](CutTenSignedUnsigned.lean) lists exactly ten admissible unsigned tuples, none with a five in an odd cell, and increasing the magnitude only tightens this check.

An affine tangent map $x\mapsto A x+b$ that fixes the signed short side up to an affine sign character can be extended to the whole ambient space, with that sign correction. Following it by the permitted opposite-cell shear removes the offset $b$ from each odd cell. Consequently the action on an XOR-normalized first cell is $x\mapsto A x$, with the linear part of the corrective sign character in the new coordinates; the constant sign does not matter because the cell is sign-normalized again. This remains an action on the complete screened list because the unsigned coefficient magnitude condition is invariant under the short stabilizer. The first cell's local sign normalization may change the even cell's sign, which remains free in the extension search.

The [standalone census](first-odd-orbits.cpp) enumerates ordered affine bases of the short support, exactly as in the six-short reduction, retaining only the maps whose sign corrections recover the fixed short signing. It lists every first-cell orbit and independently verifies their number by Burnside's fixed-point sum. Set `PRINT_ORBITS=1` to emit representative support-mask/negative-mask/size triples. The [recorded replay](first-odd-orbits.log) includes every orbit-size histogram and fixed-point sum.

## Distance lower bounds for the two-pair join

For four unsigned coefficients $a,b,c,d$, the maximum absolute value of their four-way transform is
[
  \max\{|a+b|+|c+d|, |a-b|+|c-d|\}.
]
Use the same grouping on the signed coefficients modulo three. For each channel $+$ or $-$, let $l,r$ indicate nonzero residues of the left and right pair values. The number of zeros among the sum and difference of the pair values is $h=2-2(l+r)+3lr$. At a frequency with zero short residue, this channel costs $2h$ zeros; elsewhere it costs $2-h$.

Let $p,q$ be the total active entries on the nonzero short frequencies on the left and right, across both channels. Let $d_1$ be their binary Hamming distance on those positions. On those frequencies the cost is $(p+q+3d_1)/2$, at least $\max(p,q)$. Let $d_0$ count differences between the right bits and the **complement** of the left bits on the zero short frequencies. These frequencies cost at least $2d_0$. Therefore
[
  d_0\le \left\lfloor\frac{12-\max(p,q)}2\right\rfloor, \qquad
  p,q\le 12.
]
The [exact checks](pair-screen.py) validate all 189 admissible-domain unsigned tuples, all 243 local signed tuples and 400 deterministic packed controls against direct Walsh formulas. This suggests indexing pairs by complementary signatures near the observed zero frequencies rather than relying exclusively on a generic SAT solver.

The orbit counts and packed checks are external exact computations, not end-to-end Lean. The reduction has **not** ruled out any of the 7,226 fixed first-cell cases or resolved [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4).
