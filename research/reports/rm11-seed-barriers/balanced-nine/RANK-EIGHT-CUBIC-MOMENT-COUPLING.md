# Rank-eight cubic moment coupling of the deletion and zero masks

This is a necessary condition for the two remaining rank-eight
quadratic residues of [balanced nine-variable nonlinearity 242](https://arxiv.org/html/2610.17897v2#S4).
It does not decide either profile and is not Lean-verified.
Use the notation of the [defect moments](RANK-EIGHT-DEFECT-MOMENTS.md)
and [odd-low restriction](RANK-EIGHT-LOW-PARITY.md).

Let D be the spatial deletion support (the support of the
ternary U row), and A the frequency zero mask of U. Let ell
be the inverse polar matrix of Q in the chosen coordinates,
and let D' = ell^T D. Then there is a vector a such that
the indicator of the symmetric difference (D'+a) △ A
belongs to RM(4,8).

Indeed, D' and A both have even cardinality, vector sum zero
and identical second-moment matrices, the polar matrix of the
dual quadratic q. For a set S, let N_S denote the square-free
degree-three polynomial whose coefficient on coordinates
i,j,k is the sum modulo two of x_i x_j x_k over x in S.
Write q=q_1+q_2 for its homogeneous linear and quadratic parts.

Use the same paired autocorrelation congruence as in the
odd-low proof:
s Dbar + 2 H(L) = 10 epsilon + H(C) modulo 16,
where Dbar=H(d) composed with ell, s=(-1)^q,
epsilon=epsilon(0)s, and C=1_A+2·1_B. Write
Dbar=t+4 L_1+4 M_2−8 N_(D') modulo 16, taking L_1
and M_2 as the linear and quadratic coefficient groups.
Modulo two, M_2=q_2. Since t and 10 epsilon(0) are
both 2 modulo 4, the cubic part of
(t−10 epsilon(0))s vanishes modulo 16. The term 2 H(L)
also has no cubic part modulo 16.

The cubic part of H(C) is −8 N_A: the 2·1_B term
vanishes in degree three. The remaining cubic terms on
the left are −8 N_(D') and −8 times the degree-three
part of (L_1+q_2)q. In the Boolean polynomial ring q_2²=q_2,
so this gives the exact identity
N_(D') + N_A = [(L_1+q_1) q_2]_3
over F2, where brackets retain degree three.

For any translation by a, the cubic coefficients of D'+a
differ from those of D' by the degree-three part of
(a·x)q_2: expand the translated monomials and use the common
second moments, vanishing first moments and even cardinality.
Choose a whose coordinate coefficients are L_1+q_1 modulo two.
The symmetric difference (D'+a) △ A is now orthogonal to
every Boolean monomial of degree at most three. By Reed–Muller
duality, its indicator is in RM(4,8).
