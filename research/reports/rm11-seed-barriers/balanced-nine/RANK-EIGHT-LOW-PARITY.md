# Rank eight forces an odd V-low count

This is a necessary condition for the two remaining residue
profiles. Let d(x)=1_D(x)+2·1_F(x) be the unsigned correction
of the distinguished V row relative to minus the bent sign,
and let t=sum d=z+2w. Normalize coordinates so that the bent
dual has phase epsilon(b)=epsilon(0)s(b), with s=(-1)^q
and q(0)=0 a nonsingular quadratic on eight variables.
Write L for the V low mask and C=1_A+2·1_B for the U defect
mask of the moment argument.

For b≠0 let U_corr and V_corr be the autocorrelations
of the two ternary spatial rows. Their supports are complements,
and their support sizes are even. Each autocorrelation is
twice a sum over pairs {x,x+b}, whose signs disappear modulo
two. The numbers of occupied pairs for complementary supports
differ by (256−2z)/2, which is even. Therefore
U_corr(b)≡V_corr(b) mod4.

From U²=64+80Q−64C, U_corr=(-10epsilon-HC)/4 away from zero.
From V²=204−4delta−128L, the bent convolution gives
V_corr=(-s H(d)(ell b)−2HL)/4, where ell is the nonsingular
linear polarity and the phases may have affine linear parts
absorbed in the coordinate convention. With epsilon(b)=epsilon(0)s(b),
write Dbar(b)=H(d)(ell b). The evenness of V_corr gives
s Dbar+2HL≡0 mod8. Their congruence modulo four yields
s Dbar+2HL≡10epsilon+HC mod16.

The second identity also holds at b=0: its difference
equals 4(z−(256−z)) modulo16 by the DC scalar energy
identities, and z is even. The first identity likewise
holds at zero since t+2m≡0 mod8, from 4z=208+t+2m and even z.

Expand all functions in the square-free Boolean coordinates.
The first identity implies that the nonconstant linear
coefficients of Dbar are multiples of four, and its quadratic
part divided by four modulo two is (t/2 mod2) times q's
quadratic part. The quartic coefficient of s·Dbar mod16
then comes only from t·s: multiplying −2q by the quadratic
part of Dbar gives a multiple of 8 times q² and affine
times q, which has degree at most three over F2.
The degree-four coefficient of t·s at a symplectic
four-coordinate minor is 4t modulo16. The corresponding
coefficient of 10epsilon is 8. The transforms HC and 2HL
have degree at most three and two modulo16, respectively.
Hence 4t≡8 mod16. In particular t≡2 mod4, and the energy
identity implies m odd.

The identity for V can be checked directly:
H(delta)(b)=sum_x e(x) H(sigma)(b+x)
=16 s(b) H(d)(ell b) since e=epsilon*d and
epsilon(x)epsilon(x+b)=s(b)(-1)^{B_q(x,b)}.

This is a written residue restriction in the normalized setting
of [Structural Obstructions and Radical-Coset Constraints](https://isitsolved.com/journal/2611.00013/structural-obstructions-and-radical-coset-constraints-for).
It does not exclude either rank-eight case or claim Lean verification.

## Shorter second-moment proof

There is also a proof that needs only even V autocorrelation,
not the paired congruence modulo four. Let B_Q be the polar
matrix of the residue quadratic Q in frequency coordinates.
The degree-two coefficients of H(u)/4 modulo two are exactly
the off-diagonal entries of the second-moment matrix of the
deletion support D, since u mod 2 is its indicator. The
diagonal entries vanish by the linear coefficients in
4 | H(u), so that full matrix equals B_Q. Under the linear
polarity ell = B_Q^(-1) for the dual quadratic q, the same
second moment in Dbar = H(d) composed with ell becomes
ell^T B_Q ell = B_Q^(-1), the polar matrix of q.

Thus the quadratic part of (Dbar-t)/4 modulo two is q's
quadratic part, with coefficient one. The congruence
s Dbar + 2 H(L) = 0 modulo eight instead gives t/2 modulo two
as its coefficient. Nonsingularity forces t/2 to be odd.
