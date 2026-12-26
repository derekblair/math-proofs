# Weight 112: at least sixteen low coefficients

In the rank-six weight-112 residue of
[Lou–Xu–Wang Open Problem 1](https://arxiv.org/abs/2610.17897),
the normalized V spectrum needs at least sixteen low coefficients.
With the small-deviation exclusion, the root deviation is now
limited to 8, 10 or 12. This is an exact restriction, not Lean
verification or a solution of the residue profile.

## A phase bound on the affine rank of the defects

The notation is that of the [six-dimensional reduction](RANK-SIX-ZERO-ROOT.md).
Let sigma=(-1)^Q and let h be the centered ternary inverse of
delta=sigma(Y-1), supported on the m lows. Because H_8(sigma)
equals 32 epsilon on L, and 32=-1 modulo three, h=v off L
and h=v+epsilon modulo three on L. Count the support to obtain
`weight(h)=108-m/2+3z/2`; indeed outside L it is d-(64-z),
and on L it has size z+w.

Define the sign table lambda=(2(v-h)-epsilon)/3 on L and
zero elsewhere. Its sign is -epsilon except at the w flipped
positions, where it is +epsilon. The integer identity is
`Hh = V+8 sigma - 3 H(epsilon 1_F)`,
where F is the flip set and the supported table is on L.
Set s(a)=sigma(a) H(epsilon 1_F)(a), using the six
active frequencies. It has sum 8w and squared sum 64w.
If Hh vanishes anywhere in active sector a, the V congruence
requires s(a) = -2 modulo eight. On such a direction
s^2-4s >= 12; everywhere else s^2-4s >= -4.
Thus at most 16+2w active sectors can contain any zero of Hh.

If delta has proper affine span, its integer lifted transform
Hh is supported in that span, by the signed-translation
identity. At most 32 of the 64 sectors can then have all four
frequencies nonzero. In particular, if w<=7, delta has full
affine rank eight. When w=0, the same identity directly
gives Hh=V+8 sigma, which never vanishes and has peak at
most 18. In general the identity gives peak at most 18+3w.

## Exclude m at most fourteen

The weight-112 budget gives m+t<=28, m+t divisible by four,
and t=z+2w with z even. The m=0 case has h=0, contrary to
the support identity. For m=2, the root ternary uncertainty
bound (z+w)m>=64 is impossible. To see that bound, the
root mean condition gives |supp H(e)|<=m over F3, and
a group-circulant rank argument gives
|supp(e)|*|supp H(e)|>=64. Independent translates
of e can be picked successively with a nonzero coordinate
not covered by prior supports until all coordinates are
covered; the translation span has dimension |supp H(e)|.

For m=4 or 6, the exact small-support census of h has no weight
108-m/2+3z/2 in the budget. For m=8 the only admissible
weights are 104, 116, and 128, corresponding to z=0,8,16.
The last two have w<=6, conflicting with full affine rank
for a spectrum on only eight positions. At z=0, uncertainty
and the budget imply w=8,9 or 10, and the divisibility of m+t
requires w even. Ten signed positions have ternary Walsh
support at least 16 in dimension six (the exact normalized
census). At w=8 the only way to get support at most eight
is an affine three-flat with affine signs: the exact rank-wise
census and the affine sign case give a transformed affine
three-flat of eight points. Every one of these eight active
directions needs a low, using all eight lows. Consequently
delta projects into that three-flat, and Hh is identically
zero in at least 56 active sectors. This contradicts the
upper bound 16+2w=32.

For m=10 the census and weight identity require z in
{6,14,18}, hence w<=6 and full affine defect rank. The exact
rank-eight weight table leaves only z=18, w=0 and weight
130. Of the fourteen signed normalized rank-eight spectra
of size ten, the only weight-130 inverse has peak 40, not at
most 18. Equivalently it has 126 zero coefficients, while
w=0 forces no zero.

For m=12, w<=7 requires full affine rank and the smallest
possible weight is 129, whereas z<=16 gives weight at most
126. The only larger w is w=8 with z=0, giving weight 102,
absent from the exact census over all ranks.

For m=14, w<=7 always, and the low-weight condition and the
budget leave six (t,z) pairs:

| t | z | required weight of h | peak cap | minimum peak by exact census |
|---:|---:|---:|---:|---:|
| 10 | 6 | 110 | 24 | 52 |
| 10 | 10 | 116 | 18 | 36 |
| 14 | 6 | 110 | 30 | 52 |
| 14 | 10 | 116 | 24 | 36 |
| 14 | 12 | 119 | 21 | 45 |
| 14 | 14 | 122 | 18 | 30 |

The exact rank-eight census is the double-lex normalized
affine basis enumeration used in the
[fourteen-defect rank-four analysis](RANK-FOUR-FOURTEEN-DEFECT-EXCLUSION.md).
It visits 166,102,528 signed normalized leaves. For the
four required inverse weights it computes the full integer
Walsh peak directly. Every minimum exceeds its allowed cap.
Thus m>=16 and t<=12.

Replay with Python 3 and a C++20 compiler:
`python3 rank-six-weight112-small-defects.py`.
