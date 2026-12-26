# A minimum seven-cut cannot have short centered weight 104

In the 23-point branch of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), this screen excludes short centered weight 104 and raises several local correction floors for rank-four and rank-five seven-site short sides. It covers both distances. It does not exclude the whole minimum-seven branch, the rank-six short side, or the conjecture. This is a written reduction with exact integer checks, not Lean verification.

## Signed moments

Normalize affine-basis signs; each additional short point has either sign. For ranks four and five the short Walsh row A is divisible by four. The palette `A=3T+σb`, with `b∈{6,−2,−10,−18}`, forces the local correction count k even and correction XOR zero, since T≡2 modulo four. At each frequency the signed T value is congruent to 6 modulo eight if A≡0, and 2 if A≡4. Given the normalized charts, enumerate the possible exact pairs (sum T², sum σT). The required values are 128k and 16B, where B is the number of corrections on the true Walsh-support half. B is even by the total XOR. B=0 is impossible: take a radical pair outside the short frequency hull, where both signed values are −2 or 6; their average cannot vanish, but the support-half contribution would be zero.

For a centered weight divisible by eight all A are multiples of eight. The phase is then ordinary. Its radical implies the support-half XOR is zero, so B=2 is impossible. Moreover each signed value X satisfies `(X+2)(X−6)≥0` on the lattice X≡6 modulo eight. Summing over the cube gives B≤2k−24. When the exceptional phase does permit B=2, the argument in the [uniform two-pin exclusion](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-AFFINE-BASIS-TWO-PINS-ALL-COUNTS.md) still applies: the two corrections require a transverse radical and are opposite signs in a zero period coset. In particular they consume at least two collapsed pairs.

## Opposite capacity inequality

Write u for short centered weight, w for the total correction budget, p for the collapsed pairs, m_o=16 for the number of opposite spectral sites, and `u_o=128+w−3p−u`, `k_o=w−p−k` for the opposite centered weight and correction count. On the opposite support half let `upper` be the number of short centered zero sites minus the number k−B of short ordinary corrections there. The opposite-phase root puts signed coefficient +1 at those zero sites and −1 at the fixed short corrections. Filling in the opposite side changes these coefficients downward: by 4 for an occupied opposite paired correction, by 1 for an unoccupied collapsed pair, or by 2 for an ordinary change. This is the same pair-mean construction as the [two-pin check](RANK-EIGHT-D156-D158-TWENTY-THREE-POINT-RANK-FIVE-FOURTEEN-TWO-PINS.md).

For clarity, the bound can also be recovered from the palette. Write an opposite signed palette value as b=6−8j and let o be 1 for j=1,2 and 0 otherwise. Then `b²=36−32o+96(j−o)`. The coefficient o counts the opposite spectral sites. If j_c opposite paired corrections are placed on its support half, Parseval gives `sum b²=128(u_o+3k_o+6j_c)`. Consequently the spatial signed mass on that half is

    (sum b)/16 = 72 − 2(m_o+u_o)/3 − 2k_o − 4j_c.

It is at most upper−4j_c. Cancel j_c and substitute the fold formulas to obtain

    upper ≥ 2k − 2(36+4w−u)/3 + 4p.

For a transverse radical the zero count in upper is exactly (128−u)/2. For an interior radical, maximize the number of zero sites on a half over the actual short centered template. The replay uses both options and counts p≥2 only when B=2.

Even the looser bound upper≤128−u−k+B excludes u=104: the ordinary moment bound gives upper≤k, so k≤8 at w=20 or k≤16 at w=23. The short signed moments already require at least 18. For u=92 and B=2, the transverse zero count and p≥2 give k≤9 at w=20 and k≤12 at w=23, below the signed moment floor 14.

## Surviving count ranges

The integers in each cell are the remaining local correction counts, not realizable examples.

| Short rank and weight | w=20 | w=23 |
|---|---|---|
| 4, 56 | 16, 18, 20 | 16, 18, 20, 22 |
| 4, 80 | 20 | 20, 22 |
| 5, 68 | 14, 16, 18, 20 | 14, 16, 18, 20, 22 |
| 5, 80 | 16, 18, 20 | 16, 18, 20, 22 |
| 5, 92 | 16, 18 | 16, 18, 20, 22 |

The [Python replay](w136-m23-min7-phase-budget-2136.py) prints the signed moment, count and radical constraints and reduces the opposite numeric target table from 461 rows to 182 (including all rank-six rows). Its moment and count output can be run independently of that table. The [bundle](w136-m23-min7-phase-budget-2137.tar.gz.b64) also contains the numeric input and exact output.
