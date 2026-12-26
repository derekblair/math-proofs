# Zero and two flips are impossible at rank-eight half-distance 170

In both rank-eight residue cases of
[Lou–Xu–Wang's balanced nine-variable nonlinearity 242 problem](https://arxiv.org/html/2610.17897v2#S4),
the d=170 branches (m,w)=(25,0) and (23,2) are impossible.
This uses a stronger condition than the ternary-only small-side
bound: the **integer** spectrum remains tightly bounded on every
hyperplane. Four-, six-, and eight-flip branches remain at d=170,
subject to the [flip shape screen](RANK-EIGHT-D170-FLIP-SHAPES.md).
The two whole rank-eight profiles remain undecided. No Lean claim.

## Half-row rigidity when w is zero or two

Use the notation of [the ternary support argument](RANK-EIGHT-SMALL-LOW-EXCLUSION.md).
The centered ternary word h is a sign at every point outside F and
zero on F. Its integer Walsh transform is
```
Hh(a) = sigma(a) (b(a) + 3 s(a)),
b(a) = -16 - 2Y(a) is in {12,-4,-20,-36},
s(a) = sigma(a) H(epsilon 1_F)(a).
```
Consequently Hh has no zeros and |Hh|≤36+3w for w=0 or 2.
When w=2, s takes values -2,0,2; it is nonzero on exactly 128
frequencies, since the transform of two signed spikes vanishes on
one half. Its sum is 16w=32, by pairing H(sigma)=16 epsilon with
epsilon 1_F, so s=-2 at exactly 56 frequencies.
In particular |Hh|=6 can occur at at most 56 frequencies:
it requires b=12 and s=-2. If w=0, |Hh|=6 never occurs.

Choose a frequency hyperplane side. By a linear coordinate choice
and (for the opposite side) changing a sign, its restriction of
Hh is H_7(g), where g=h_0+h_1 or h_0-h_1 on the corresponding pair
of truth slices. Let g_odd equal g at odd entries, and zero elsewhere.
Write g=2a+3g_odd. Then a is ternary, because the even values
of g are 0 or ±2 and the odd values ±1 give a=-g. The support of
H_7(a) modulo three is the restricted support of Hh modulo three.
The only possible odd entries are pairs containing exactly one
point of F. For w=0 there are none; for w=2 there are zero or two.
It follows that H_7(g_odd) takes values in {-2,0,2}.

If the ternary support in the hyperplane side were contained in a
proper affine flat, a would be translation-invariant up to sign
along an annihilating direction. This first holds over F3 by
Fourier inversion, and then over the integers because a uses the
centered representatives. Therefore the integer H_7(a) vanishes
at at least 64 positions. At all those positions
Hh=3 H_7(g_odd), so the absence of zeros would force |Hh|=6 at
64 or more frequencies. This is impossible for both w=0 and w=2.
Thus **every** side has affine rank seven and at least eight points.

If a side contains exactly eight points, affine normalization gives
the support {0,e_1,...,e_7}; translating the spatial input and changing
the global sign normalize the eight ternary signs. The centered
inverse of the all-positive frequency spectrum takes the centered
residue of 8−2 wt(x). Its integer Walsh coefficients by frequency
weight 0,...,7 are -1,-1,3,3,-9,-9,27,27. Direct character summation
replays these values. The absolute Walsh multiset is invariant under
the normalization (including a possible nonzero scalar in F3 from
normalizing the inverse transform). At an absolute peak 27,
```
|Hh| ≥ 2*27 - 3*w = 54 - 3w > 36 + 3w  (w=0 or 2).
```
Hence every hyperplane side has at least nine points.

## Binary-code contradiction

Evaluating all affine forms on the ternary support gives a binary
linear [m,9,≥9] code containing all-ones. Here m is odd, so its
even-weight subcode has dimension eight and all nonzero weights
at least 10. For m=25 this contradicts [Ytrehus and Helleseth,
There Is No Binary [25,8,10] Code](https://doi.org/10.1109/18.54894);
even if the minimum were greater than 10, a parity-preserving
dimension-eight code with minimum ≥10 is excluded by the same
known upper bound. For m=23 there is also a self-contained
contradiction from the Griesmer bound for the original code:
9+5+3+2+1+1+1+1+1=24>23. The Griesmer inequality follows by repeatedly
taking the residual on the complement of a minimum-weight
codeword, dropping dimension one and retaining distance at least
the ceiling of half the old distance. Thus the w=2 result does
not depend on the historical computer search.

Run `python3 rank-eight-d170-half-row-rigidity.py` for the tiny integer
Walsh tables and numerical contradictions. This replay does not
reprove the external binary code bound or replace independent review.
