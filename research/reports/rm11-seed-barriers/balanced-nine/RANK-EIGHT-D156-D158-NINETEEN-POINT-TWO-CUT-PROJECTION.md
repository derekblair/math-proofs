# Two-site cuts need at least twenty-two local corrections

This bounds the small-side correction count for any two-site spectral cut in the nineteen-point branch of the weight-136 rank-eight residue of [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4). It leaves seven necessary numeric rows across half-distances 156 and 158. This does not exclude the two-site branch, and is not Lean verification.

Normalize the small side so its integer Walsh half-row A is +64 at 0 and d and zero elsewhere. Its centered spatial support is the hyperplane d·x=0. Let k be the small correction count, T its signed Walsh row, σ the true quadratic phase, W its Walsh row and z the unique nonzero polar radical. As in the [short-side reduction](RANK-EIGHT-D166-FINAL-EXCLUSION.md), k is even, the correction XOR is zero, and the phase is the ordinary phase since the frequency hull has codimension six. W is supported on the affine half z·x=h, with entries ±16. The prior [small-side obstruction](RANK-EIGHT-D164-SEVENTEEN-NINETEEN-FLIP-EXCLUSION.md) excludes k≤16. The signed relation A=3T+σb for b in {6,−2,−10,−18} forces T(0),T(d) in {18,22}, so k≥18. At each other frequency σT is −2 or +6; at the distinguished frequencies σT is −18 or +22.

## Project to the true phase support

Let B count the correction sites on the support of W. The sign on each correction there agrees with W/16, so the signed inner product ΣσT is 16B. Eliminating the number of ordinary magnitude-six values from Parseval gives B=2k−36, independent of which of 18 and 22 occur: each ordinary value satisfies σT=(T²−12)/4, and each distinguished value satisfies σT=(T²−12)/4−96. In particular k=18 would give B=0. This is impossible: if all corrections lie on the opposite half, T changes by the common opposite character under translation by z. Since the ordinary sign as a function of T is odd, σ also changes by that character, which puts the support of W on the correction half, a contradiction.

Thus 20≤k≤26, and both B=2k−36 and k−B=36−k are less than 18. The radical z is not d: otherwise the centered half d·x=0 could contain at most max(B,k−B)<18 corrections, contradicting its signed sum (T(0)+T(d))/2≥18. In particular 0 and z are not both distinguished frequencies. At frequency zero the signed transform restricted to the support of W is

    σ(0)(T(0) + (−1)^h T(z))/2 = (σ(0)T(0) + σ(z)T(z))/2.

Here σ(z)=(−1)^hσ(0). The right side lies in {−10,−6,10,14}, so its magnitude is at least six. Since B=4 when k=20, this excludes that count. The remaining small counts are 22, 24 and 26.

The full correction affine rank is seven: the ordinary sign is an odd function of T, so any affine half containing all corrections would also contain the entire support of W, which has size 64, and would force B=k. Hence some correction is outside the centered half d·x=0. Its number of corrections is even because the correction XOR is zero, so at least two corrections are outside. Each requires a collapsed pair, whence p≥2.

## Remaining opposite targets

For total correction count w, the opposite correction count is k'=w−k−p, and its centered weight is u'=64+w−3p. Using p≥2 leaves just these numerical rows (w,k,p,k',u'):

    24 22 2 0 82
    27 22 2 3 85
    27 22 3 2 82
    27 22 4 1 79
    27 22 5 0 76
    27 24 2 1 85
    27 24 3 0 82

The opposite side contains 17 spectral sites. Its centered spatial zeros are not the zeros of its Walsh half-row A'. In particular, they do not imply k' is positive or even. Further opposite-side arguments are required.

Run `python3 w136-m19-two-cut-projection.py` to reproduce the palette, moment, and numerical-target arithmetic.
