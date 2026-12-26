# Twelve ternary defects are impossible in the remaining rank-two cases

In the anisotropic rank-two residue profile of the balanced nine-variable
nonlinearity-242 problem, the previous results leave three candidate
triples ((t,m,d)):
[
(0,12,142),qquad(0,16,140),qquad(1,12,140).
]
This note excludes **both twelve-defect triples**. Only ((0,16,140))
can remain in this profile. This does not exclude the other quadratic
residue profiles or settle the balanced problem.

## Binary moments from the Walsh residue

Use the notation of [the rank-two reduction](RANK-TWO-RADICAL-OBSTRUCTION.md).
The eight-dimensional spatial variable is (z=(x,y)), with two active
coordinates (x) and six radical coordinates (y). Let (R) denote the
binary indicator of the support of (u). Since
[
U(a)=Hu(a)equiv4Q(a)pmod8,
]
all (U(a)) are divisible by four, and (U(0)=0).
For each coordinate (i), subtract (U(0)) from (U(e_i));
the result is (-2sum_{z_i=1}u(z)). Divisibility by four
and (uequiv Rmod2) force
[
sum_z R(z)z_i=0quad	ext{over }mathbb F_2.
]
For distinct (i,j), the second finite difference at zero is
(4sum_{z_i=z_j=1}u(z)). Reducing the normalized difference
modulo two yields the coefficient of (a_i a_j) in (Q).
In this anisotropic rank-two normalization, that coefficient is
one for the pair of active coordinates and zero for all other
pairs. The support of (u) has even size, and its degree-at-most-two
binary moment vector therefore equals that of
the four-element linear plane (L={(x,0)}).
The full eight-dimensional space has zero moments of these degrees.

## Removing the fixed four-point contribution

Let (delta=(-1)^Q(Y-1)) over (mathbb F_3), as in the rank-two
reduction, and (T) be the binary support indicator of
(Hdelta). Outside (L) the ternary inverse identity gives
(v=Hdelta) modulo three. On (L), the uncorrected value of (v)
is (-epsilon). In both twelve-defect cases (t) is zero or one;
therefore the correction only deletes zero or one of those
entries and never flips its sign. At deleted entries (T=R=1);
at retained entries (T=R=0). Off (L), (R) and (T) are
complementary. Consequently
[
R=1+T+mathbf1_Lquad	ext{over }mathbb F_2.
]
Subtracting the equal binary moment vectors of (R) and
(mathbf1_L), and the zero moments of the full space, proves
that **all binary moments of (T) of degree at most two vanish**.
Equivalently (T) is orthogonal to (mathrm{RM}(2,8)).
The ternary support-size identity from the preceding reduction
now gives
[
|operatorname{supp}Hdelta|=144-m/2-3w=138,
]
since (m=12) and there are no sign flips ((w=0)).

## Exact sparse-transform exclusion

If the affine span of the twelve points of (operatorname{supp}delta)
has dimension (r), a frequency translation factors out a character,
and an invertible linear coordinate change puts the span on the
first (r) coordinates. The support of the ternary transform
then repeats (2^{8-r}) times. Its weight 138 forces (rge7).
If (r=7), there are 69 support points in the reduced space;
the first moment on the unused coordinate is therefore one,
contrary to the moment condition. So (r=8).

For full affine rank, choose nine support points forming an
affine basis and normalize them to (0,e_1,ldots,e_8).
Multiplying the frequency data by an affine sign character
makes their nine signs positive. This translates the transform
support; having all binary degree-at-most-two moments zero
is invariant under affine maps. The three additional points
give an (8	imes3) binary matrix. A permutation of the eight
coordinate axes sorts its rows as three-bit integers without
changing any condition. Enumerate every weakly increasing
list of eight such rows, rejecting repeated extra points or
extra points in the basis. For each list try all eight signs
on the extra points. This covers every normalized possibility.

The replay checks **35,152** weighted support representatives.
Exactly **102** have a ternary transform of weight 138.
Not one has all binary moments through degree two equal to
zero. The checker also recomputes each of the 102 ternary
transforms by direct integer character sums, independently
of its packed bit-plane computation. Run
`python3 radical-ternary-rm5.py`.

Thus the anisotropic rank-two residue profile forces
(t=0,m=16,d=140). In particular, the remaining ternary
transform has weight 136, zero binary moments through degree
two, and vanishes on the four points of (L).
This is an exact finite calculation combined with analytic
reductions, not yet a Lean proof or a full conjecture solution.
