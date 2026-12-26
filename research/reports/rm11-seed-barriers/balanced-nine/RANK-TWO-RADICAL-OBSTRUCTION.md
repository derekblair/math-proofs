# The anisotropic rank-two residue case: only three possible half distances

This is a necessary-condition result for the balanced nine-variable
NL-242 problem, not a complete exclusion. Use the normalized residue
[
 W_g(a,c) equiv 4c+8Q(a) pmod {16}
]
from [Lou–Xu–Wang](https://arxiv.org/abs/2610.17897) and the
[balanced-nine structural analysis](https://isitsolved.com/journal/0487fae7e0af).
That analysis leaves the rank-two, weight-192 profile open.
Under this profile, the two 8-variable halves have Hamming distance
**138, 140, or 142**. More precisely, the six triples in the last
table are the only ones left by this proof.

## Integer and ternary reductions

Write the 8-dimensional frequency space as ((a,b)) with (a) in
two active coordinates and (b) in six radical coordinates. In the
anisotropic rank-two profile (Q(0,b)=0) and (Q(a,b)=1) for
(a
e0). Write spatial coordinates as ((x,z)) in the dual
decomposition. Let (u,vin{0,pm1}) be the half-sum and
half-difference of the two sign tables, so their supports partition
the space and (d=|operatorname{supp}v|) is the even half distance.
Write (H) for the 8-bit unnormalized Walsh transform. Put
(U=Hu), (Y=(-1)^Q Hv),
(h_0=|{b:U(0,b)=0}|),
(h_2=|{(a,b):a
e0, |U(a,b)|=4}|), and
(m=|{(a,b):Y(a,b)in{-6,2}}|).
The residue and cap imply (U(0,b)in{0,pm8}),
(U(a,b)in{pm4,pm12}) for (a
e0), and
(Yin{-14,-6,2,10}).

The Walsh transform of ((-1)^Q) is (128epsilon) on the four
spatial points (L={(x,0)}), with (epsilon=pm1) there, and
zero elsewhere. On (L) let (z_0) count the zeros of (v), let
(w) count entries equal to (+epsilon), and put (t=z_0+2w).
Then (sum Y=128(t-4)). Parseval on (U), and the pointwise
identity (140-4Y-Y^2=128,1_{Yin{-6,2}}), give
[
 d=132+h_0/4+h_2/2=148-2t-m/2,qquad
 h_0+2h_2=64-8t-2m.
]
In particular (m) is divisible by four. The function
(U(0,cdot)/8mod 2) has degree at most three: the unscaled
integer Walsh polynomial on the six radical coordinates has every
degree-(j) monomial coefficient divisible by (2^j).
Since (U(0,0)=0), its complement is nonzero and has binary
Reed–Muller weight at least eight. Thus (h_0ge8),
(dge134), and (tle7).

Over (mathbb F_3), let
(delta=(-1)^Q(Y-1)). It has support size (m). Since
(H^2=256Iequiv I), (vequiv H((-1)^Q)+Hdelta).
The first term is (-epsilon) on (L), zero elsewhere. On (L)
the correction (Hdelta) is nonzero precisely where (v) is
zero or opposite to (-epsilon). Therefore
[
 |operatorname{supp}Hdelta|=d-4+2z_0+w=144-m/2-3w.
]
The exact possible output support sizes for (m=0,4,8) are
respectively ({0}), ({64,160,256}), and
({32,80,104,116,128,152,164,170,176,188,200,224}).
The replay obtains these by taking an affine basis of the support,
normalizing it to (0,e_1,ldots,e_r), and using an affine character
to set those (r+1) signs to (+1). All remaining positions and
signs are enumerated. A character factor or affine change preserves
output support size, and an (r)-dimensional table repeats
(2^{8-r}) times outside those dimensions.
Since (0le wle3), none of the displayed sets includes the required
size (144-m/2-3w). Thus (mge12).

## A coupled constraint on radical spatial blocks

Let (C(z)=sum_x u(x,z)) be an **integer**. Its six-dimensional Walsh
transform is (U(0,b)); hence
[
 E:=sum_z C(z)^2=64-h_0,qquad
 |H_6 C|_inftyle8.
]
For each of the three (a
e0), put
(D_a(z)=sum_x(-1)^{acdot x}u(x,z)mod3).
Its six-bit spectrum over (mathbb F_3) is supported on the
positions where (|U(a,b)|=4); positions of magnitude 12 vanish.
Thus the total frequency support count of these three spectra is
(h_2). At each (z), reconstruct the four integer values (u(x,z))
by taking the ternary two-bit Walsh transform of
((C(z),D_1(z),D_2(z),D_3(z))) modulo three and lifting each residue
uniquely to (0,1,-1). The divisor four equals one in (mathbb F_3).

The following table lists the possible
((|operatorname{supp}_x u(x,z)|,C(z)^2)) for the indicated number
of nonzero (D_a(z)). It follows by evaluating the 81 ternary
4-tuples.

| Nonzero (D_a(z)) | Possibilities |
|---:|---|
| 0 | (0,0), (4,16) |
| 1 | (2,4), (4,0) |
| 2 | (2,0), (3,1) |
| 3 | (1,1), (3,9), (4,4) |

At least two active frequency cosets must contain a magnitude-four
term. Otherwise the ternary Fourier support of (u) in its active
coordinates would lie on a single line through zero. Then (u)
would be invariant under an active translation, over both
(mathbb F_3) and the integers by uniqueness of its lift. Its
integer Walsh spectrum would vanish on an entire nonzero active
coset, contradicting the allowed magnitudes 4 and 12 there.

If (h_2le3) and only two (D_a) occur, one is a single signed
character and is nowhere zero. Then every block has at least two
nonzero (u) entries, giving at least 128 in total, impossible
since (|operatorname{supp}u|=256-dle122). If all three occur,
each is a single character and the energy table gives (Ege64),
also impossible. Consequently **(h_2ge4)**.

## Excluding the last high-defect layer

Put (s=t+m/4). The identities and (h_0ge8,h_2ge4) imply
(sle6). At (s=6), they force (d=136),
(h_2=4), (h_0=8), (|operatorname{supp}u|=120), and (E=56).
The distribution of the four nonzero spectral terms among the
three active cosets must be one of the following, up to order.

- **(3,1,0):** One (D_a) is nowhere zero and another is
  identically zero. The block support is at least 128.
- **(2,2,0):** Each two-term ternary transform is supported on
  an affine hyperplane of the six-dimensional radical space.
  Their joint size (k) is 0, 16 or 32. The counts of blocks
  with zero, one, and two active (D_a)'s are
  (k,64-2k,k), respectively. Let (z_1) count the zero-active
  blocks choosing ((4,16)), (y) the one-active blocks
  choosing ((2,4)), and (x_1) the two-active blocks choosing
  ((3,1)). Then
  [
  4z_1+4(64-2k)-2y+2k+x_1=120,qquad
  16z_1+4y+x_1=56.
  ]
  For (k=0) support is at least 128. For (k=16) the
  equations give (x_1+8z_1=-8); for (k=32) they give
  (z_1=0,x_1=56>32).
- **(2,1,1):** Exactly half the blocks are three-active, on an
  affine hyperplane (M), and half are two-active. The
  two-active contribution to (E-|operatorname{supp}u|) is
  always (-2) per block. Each three-active block contributes
  0 unless its type is ((3,9)), in which case it contributes 6.
  The observed difference (-64) forbids every ((3,9)) block.
  In either other three-active type, the direct four-point lift
  gives (C(z)operatorname{sgn}(D_1(z)D_2(z)D_3(z))ge1).
  The product is a signed character on (M): each one-term
  transform is a signed character, and the two-term one restricts
  to a signed character on its nonzero hyperplane. Consequently
  the absolute character sum of (C) over (M) is at least 32.
  Such a sum is a half-sum or half-difference of two coefficients
  of (H_6 C), and is at most 8. Contradiction.

Thus (sle5). With (mge12), the surviving necessary profiles are:

| (t) | (m) | Half distance (d) |
|---:|---:|---:|
| 0 | 12 | 142 |
| 0 | 16 | 140 |
| 0 | 20 | 138 |
| 1 | 12 | 140 |
| 1 | 16 | 138 |
| 2 | 12 | 138 |

Run `python3 radical-small-defect.py` to reconstruct the ternary
support census, local block table, character-sign test, and numerical
endgame. The other residue profiles and all six surviving triples
remain open here. No Lean or external-review claim is made.
