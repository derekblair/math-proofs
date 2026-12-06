# Coupled cubic moments in the remaining rank-eight profile

For [Lou–Xu–Wang Open Problem 1](https://arxiv.org/html/2610.17897v2#S4), consider the weight-136 rank-eight quadratic residue. This is a necessary constraint on joint completions, not an exclusion of a half-distance. The calculations below are written and independently checked by exact arithmetic, not Lean.

Write (H) for the unnormalized 256-point Walsh transform. Let (q) be the residue quadratic, (sigma=(-1)^q), and (epsilon=Hsigma/16); write (epsilon_0=epsilon(0)). Let (L) be the polar map of the quadratic underlying (epsilon/epsilon_0) in the chosen coordinates. Let (u,v) be the complementary ternary rows and (S=operatorname{supp}u). On the complement, (v=-epsilon) except at the flip positions (F). If (A) is the singular zero set of (H u), (B) is its active magnitude-four set, and (M) is the low set of (sigma H v), put (C=1_A+2,1_B).

For any shift, the two periodic autocorrelations agree modulo four. Away from zero, each is twice a signed unordered pair count, and the unsigned pair counts for complementary supports differ by the even integer (128-|S|). At zero the difference is (2|S|-256), also divisible by four. Thus (H((H u)^2-(H v)^2)) is divisible by 1024 at every shift.

The two amplitude identities are ((H u)^2=104-40sigma-64C) and ((H v)^2=140-4sigma H v-128,1_M). Walsh convolution and the quadratic shift formula give
[
 H(sigma H v)(b)=16epsilon_0epsilon(b)left[H(1_S+2,1_F-1)(Lb)ight].
]
Dividing the autocorrelation congruence by 64 and absorbing the constants divisible by 16 yields the following joint constraint at every (b):
[
 H1_S(Lb)+2H1_F(Lb)
 equiv epsilon_0igl(10+epsilon(b)[HC(b)-2H1_M(b)]igr)
 pmod {16}.
]

## Recovering the spectral XOR

Write both sides as integer multilinear functions of the eight Boolean coordinates of (b), modulo 16. The cubic coefficient on the left is (-8) times the parity of the corresponding third moment of the transformed deletion support, because (2H1_F(Lb)) has zero cubic coefficients modulo 16. On the right, the cubic coefficient of (2epsilon H1_M) depends on (M) only through its known cardinality and its point XOR. In fact if (M_1,M_2) have the same cardinality and their XORs differ by (t), the difference in the scaled cubic coefficients is
[
 t_i L_{jk}+t_j L_{ik}+t_k L_{ij}
 quad	ext{in }mathbb F_2,qquad i<j<k.
]
To see this, expand the Walsh characters and the quadratic sign on a Boolean cube. The constant terms cancel, each quadratic coefficient of (2H(1_{M_1}-1_{M_2})) is a multiple of 8 and has to multiply a nonconstant term divisible by 2, and its cubic coefficients vanish modulo 16. The remaining contribution comes from the product of its (-4t_i) linear coefficient modulo 8 and the (-2L_{jk}) quadratic coefficient of (epsilon) modulo 4. Cubic coefficients of the sign itself are multiples of four and cannot contribute.

The resulting linear map is injective: in a symplectic basis, for any coordinate of (t) select a full symplectic pair disjoint from its own pair. The coefficient on that triple is exactly that coordinate. Consequently for fixed (A,B), spectral cardinality and deletion support, there is at most one compatible spectral XOR, and 48 independent linear checks on the 56 cubic coefficient bits. Conversely the possible deletion-support third-moment tensors lie in a known affine family of size at most 256. The checks are useful only when coupled to candidate support geometry; allowing the moments to vary unconstrained does not exclude a boundary case.

Run `python3 w136-coupled-autocorrelation-1742.py` to check the quadratic shift, modular transform and cubic wedge controls. The random inputs do not purport to solve the full amplitude constraints. The test uses the exact unnormalized squared-spectrum residuals for arbitrary complementary ternary rows when checking the generalized congruence.
