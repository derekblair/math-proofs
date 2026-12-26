# The twenty-defect case has at most two nonsingleton sectors

This is a restriction on the surviving t=0, m=20, w=0 profile at distance
146 in the anisotropic rank-four residue of Lou–Xu–Wang Open Problem 1.
It is a written argument with exact finite checks, not a Lean proof.
Neither this profile nor the separate one-flip profile is closed.

Use active directions a in the four-dimensional active frequency space,
and radical spatial coordinates z in a second F_2^4. Let J_u(a,z) and
J_v(a,z) be the local 16-point active transforms. Their Walsh transforms
in z are U(a,b) and V(a,b). All local entries J_u and J_v are even,
by the [previous parity result](RANK-FOUR-M20-ODD-EXCLUSION.md).
Put B_u = J_u/2 mod 2 and B_v = J_v/2 mod 2.

## A shared affine family of quadratic forms

For fixed a, B_u as a function of z has degree at most two. The
coefficient on any cubic monomial is the sum of J_u/2 over the
coordinate three-flat through zero, namely
(U(a,0)+U(a,e_j))/4 for the missing coordinate j. This is even
because U is constant mod 8 in each sector and divisible by four.
The quartic coefficient is U(a,0)/2 mod 2, also zero. On the V side,
the corresponding coefficients are all one because V is constant
mod 8 in each sector and 2 mod 4. Hence the adjusted word
C_v = B_v + 1_{z != 0} also has degree at most two. (The indicator
has all nonconstant squarefree ANF coefficients equal to one.)

For any z and a, B_u(a,z)+B_u(0,z) is the pairing of a with the
XOR of spatial u-support positions in that fiber. Since u and v
have complementary support and the full four-space has XOR zero,
B_v has precisely the same linear part in a. Thus the alternating
polar matrices in z of B_u(a,.) and C_v(a,.) have the form
M(a) and M(a)+D, where M is affine in a and D is fixed.
The two Pfaffians P(a)=Pf(M(a)), P'(a)=Pf(M(a)+D) are Boolean
quadratics with identical degree-two parts.

## Both Pfaffians are constant

In the ten active U sectors, the number k of low-magnitude entries
is 0, 2, 4 or 6 by the
[even-count check](RANK-FOUR-DISTANCE146-EVEN-COUNTS.md).
The distinguished inverse entry is zero. Enumerating the low
supports up to affine frequency normalization, all signs up to an
overall sign, and even integer inverse entries within [-16,16],
gives 4,304 normalized signed rows. Every corresponding polar
matrix is singular. Therefore P vanishes on the ten active points
{q=1}. Exact enumeration of the 2,048 Boolean quadratics shows
only 0 and 1+q vanish on these points.

Each V sector has at least one low entry, so at least twelve
sectors are singletons. In a singleton sector the low value is 2
and there are six high values 10. The exact local calculation
shows that C_v is bent in every singleton sector. Hence P' equals
one on at least twelve points. If P were 1+q, P' would differ
from it by an affine function and would remain rank four, with
weight 6 or 10. Thus P=0, and P' is affine. Since its weight is
at least twelve, P'=1 everywhere. Every adjusted V parity word
is therefore bent.

## What remains

For V, count low entries k and their subset n2 at value 2.
The sector mean -4 requires 3 n10 + k + n2 = 20.
Every sector has 1 <= k <= 5. A normalized exact census of
38,005 local spectra tries every support and label assignment
consistent with the mean. No even inverse in a k=2 or k=4 sector
has bent adjusted parity, whereas the verified odd-k rows do.
Since the total low count is 20 over sixteen sectors, the only
possibilities are fourteen singletons and two triples, or fifteen
singletons and one quintuple.

There is a further exact restriction on M: its linear direction
subspace W in the six-dimensional alternating matrix space has
dimension at most two. Its two translates must be entirely Pf=0
and entirely Pf=1. The verifier regenerates all binary subspaces
and all their cosets. The numbers admitting both kinds of coset
are 1, 63 and 315 in dimensions 0, 1 and 2, and zero above.
Consequently the V parity quadratics have at most four distinct
polar matrices. Within each fiber of a common linear quotient of
dimension at most two on active frequencies, they differ only by
linear functions of z (all adjusted V words vanish at z=0).

Replay: run `python3 rank-four-m20-even-pencil.py` with NumPy.
The checker verifies all local arithmetic and uses no numerical solver.
