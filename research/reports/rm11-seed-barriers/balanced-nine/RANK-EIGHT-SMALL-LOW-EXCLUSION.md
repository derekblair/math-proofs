# At least fifteen low coefficients in either rank-eight profile

In the two remaining residue profiles of
[balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4),
the low count m is at least 15 and the half-distance d is at
most 174. At d=174, only m=19 with zero flips remains. These
are exact necessary restrictions, not profile exclusions or
Lean verification.

Let F be the set of flips and w its size. In the notation of
the earlier notes, define h as the centered ternary inverse of
sigma(Y−1). Its transformed ternary support has exactly m
terms. Since H(sigma)=16 epsilon and 16=1 in F3, one has
h=v−epsilon over F3. In integers h agrees with epsilon at
ordinary sites, has the opposite sign at deletions, and
vanishes at flips. Thus wt(h)=256−w. Its integer transform
satisfies Hh=−16 sigma−2V+3 H(epsilon 1_F).

Put s(a)=sigma(a)H(epsilon 1_F)(a). Then sum s=16w and
sum s²=256w. If Hh(a) vanishes, 3s(a)=16+2Y(a), whose only
admissible multiples of three give s=-4 or 12. There
s²−8s=48, whereas everywhere it is at least −16. Hence
Hh has at most 64+2w zeros. If w is odd there are none, as
s is everywhere odd and cannot be −4 or 12.

If the ternary spectrum is supported in an affine r-flat,
h is invariant up to a sign under shifts in the annihilator
of its direction. Its integer Walsh transform is supported
in the same affine flat, hence has at most 2^r nonzero
values. Since m+w≤49 and m is positive, this shows r≥7
and r=8 if w<32. In particular m≥8, and oddness makes m≥9.

Normalize an affine basis of the ternary support and its signs,
and enumerate the additional coordinates and signs. The
following are the maximum inverse ternary weights in the exact
replay:

| m | Affine rank seven | Affine rank eight |
|---:|---:|---:|
| 9 | 198 | 171 |
| 11 | 206 | 197 |
| 13 | 232 | 211 |

All are too small for 256−w with w≤49−m, except the weight
232 in the rank-seven m=13 bank. That yields w=24, which
forces rank eight. For rank seven the next largest weight
is 214, again too small. Thus m≥15. The scalar relation
3z=208+2(m+w) gives z≥80, where d=256−z.

## Remove the first endpoint and narrow the next one

Let theta be the ternary spectrum of h. For nonzero b,
(theta * theta)(b)=−H(1_F)(b), because h²=1−1_F and
256=1 in F3. Thus every nonzero direction in the ternary
support of H(1_F) must be the sum of some unordered pair
of distinct points of supp(theta).

At z=80 the only possible odd m≥15 is m=15,w=1. A one-point
flip gives nonzero coefficients in all 255 nonzero directions,
more than the 105 available pairs. Thus z≥82 and d≤174.

At z=82 the possibilities are (m,w)=(19,0),(17,2),(15,4).
For w=2, H(1_F) is nonzero on a hyperplane of size 128.
The full affine-rank-eight support of theta meets both its
cosets. At most choose(16,2)=120 pairs contribute differences
inside that hyperplane; 127 are required.

For w=4, an affinely independent flip set has ternary
transform support 160, again too many. An affine plane has
support a linear codimension-two flat of size 64. For 15
spectral points spanning all eight dimensions, projecting
to the two-dimensional quotient gives one of the only
occupancy patterns that can supply the 63 within-flat
differences: (13,1,1,0), (12,2,1,0), (12,1,1,1).
In either three-coset pattern, the two small occupied cosets
give uncancelled pair sums in the direction of the missing
coset. In the four-coset pattern the large coset paired with
a singleton gives twelve distinct positions in an exterior
direction, and the other two singletons supply only one
possible cancellation. These are contradictions, leaving
only (19,0) at d=174.

Run **python3 rank-eight-small-low-exclusion.py** with C++20
to replay the small signed supports and pair counts.

## The half-distance 172 gap

At d=172, z=84, so m+w=22, and the possible (m,w) are
(21,1), (19,3), (17,5) and (15,7). The respective minimum
unsigned ternary Walsh support sizes of the flip masks are
256, 192, 176 and 136. The last two come from the exact
tiny affine-support replay above; the first two follow
from a point and from the unique three-point affine type.
Each requires at least one fewer nonzero pair sum, more
than the respective maxima 210, 171, 136 and 105.
Therefore d=172 is impossible, even though the separate
d=174 case with no flips is not decided.
