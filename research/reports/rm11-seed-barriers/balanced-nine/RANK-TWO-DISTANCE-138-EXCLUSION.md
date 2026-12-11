# Distance 138 is impossible in the anisotropic rank-two case

In the balanced nine-variable nonlinearity-242 problem, the normalized
anisotropic rank-two, weight-192 profile already forced half distance
138, 140, or 142. This note **rules out 138**. Thus only 140 or 142
can occur in that profile. The other residue profiles and the full
balanced problem are not settled. The proof is finite and exact, not
yet checked in Lean.

## Setup and certified reductions

Use the notation and identities in
[RANK-TWO-RADICAL-OBSTRUCTION.md](RANK-TWO-RADICAL-OBSTRUCTION.md)
and [RANK-TWO-ACTIVE-COLUMNS.md](RANK-TWO-ACTIVE-COLUMNS.md).
For distance 138, the previous argument forces (h_2=8,h_0=8),
the radical energy (sum C^2=56), and
(|operatorname{supp}u|=118). Each of the three nonzero active
indices (a) has integer column (J_a(z)) whose Walsh spectrum has
(k_a) entries of magnitude 4 and 64 minus (k_a) of magnitude 12.
Thus (sum_a k_a=8). Its centered ternary reduction (D_a(z)) is
the centered lift of the signed low-frequency character sum.

The first-stage local moment argument uses all sorted partitions
of eight with at least two nonempty columns and at most one singleton.
The established sparse-moment table gives the support size (N_a)
and possible signed inner products (sum J_aD_a); for sizes five
through seven only the exact support spectrum is needed. These
support sizes follow from the affine-basis ternary support census
in `radical-small-defect.py`, divided by four. Extending a six-variable
table to eight variables by making the two new coordinates unused
multiplies the transform support size by four.
Dot-product certificate replay discards 87 moment profiles.

To refine the survivors, regard the 2-, 3-, or 4-term columns as
functions of local affine coordinates consisting of the independent
frequency differences. A two-term support is a hyperplane, and a
three-term support is the complement of one point in its two local
coordinates. For four terms, the parallelogram gives a single point
or full support; the affine-independent case has three local
coordinates, with support at five of the eight patterns. After
factoring a common sign character and fixing the first sign to
positive, the omitted three patterns are those where exactly two
of the three remaining signs are negative. The joint image of all
local coordinates is an affine subspace with each individual
projection onto; all fibers have equal size. Reduced row bases
enumerate all such subspaces. Appending the joint indicator counts
gives 248 further exact exclusions, leaving three support profiles:
[
egin{array}{c|c|c}
(k_1,k_2,k_3)&(N_1,N_2,N_3)&(S_1,S_2,S_3)\
hline
(0,4,4)&(0,40,40)&(0,-20,-20)\
(2,2,4)&(32,32,40)&(-4,-4,-11)
end{array}
]
The first row occurs in two joint distributions with an active
support intersection of size 34 or 36. The second row occurs in one
joint distribution.

### Signed fiber means eliminate ((2,2,4))

The first two nonzero active characters are independent. A
(z)-dependent affine translation in the two active spatial
coordinates can make their low spectral origins and overall signs
canonical, simultaneously. The third row then has a remaining
relative signed character, constant (+1), constant (-1), or
the sign of an extra nonconstant affine bit. Relative low signs
within an affine-independent closure are included as offsets of
its own local affine map.

In a two-term closure the normalized Walsh coefficients are
(4,4). For the four-term row let the local frequency basis be
(0,e_1,e_2,e_3) with low coefficients 4. The condition
(S=-11) says exactly one of its other four closure coefficients
is (+12), and the other three are (-12), by the signed
four-term identity in the preceding report. For each local
fiber, the required integer sum of the column (demodulated if
necessary) is the Walsh transform of those exact closure
coefficients divided by the local space size. This follows by
ordinary Fourier inversion on the quotient. It is an exact
local condition, not merely a mod-3 one.

Enumerate the affine joint images as above, adding the relative
bit where required. In a joint fiber the ternary active entries
are fixed; the three choices for (Cmod3) determine the
four-point integer lift of (u). The fiber size, the global
support and energies, and the exact signed fiber means are
linear equations in the counts of these three lift types in
each fiber. All 408 such profiles have a verified Farkas
contradiction. The coefficients have nonnegative dot product
with each local type and negative dot product with the target
totals. No claim rests on solver status or rounding.

### Integer totals eliminate ((0,4,4))

The ternary-zero column still has integer spectrum consisting
entirely of (pm12), hence energy 144. Its spatial values can
only be 0 or (pm3), so exactly 16 blocks have its magnitude
3. Examination of the 81 four-point integer lift types shows
that this expression is nonzero only in a block where the two
other ternary columns are active, and then precisely in the
type having (u)-weight 3 and (C^2=1). Every other
both-active block has weight 2 and (C^2=0).

Let (j=34) or (36) be the number of both-active blocks.
Since the two supports each have size 40, there are (80-2j)
one-active blocks and (j-16) zero-active blocks. Write (y)
for the number of one-active blocks with ((u	ext{-weight},C^2)
=(2,4)), and (z) for the number of zero-active blocks with
((4,16)). The exact weight and energy equations are
[
2j+16+4(80-2j)-2y+4z=118,qquad 16+4y+16z=56.
]
For (j=34) these give (6z=3); for (j=36) they give
(6z=9). Neither has an integer solution.

This excludes every distance-138 profile. Run
`python3 radical-distance138-certificates.py` for the
standard-library replay. The optional `--make` path uses a
numerical solver only to discover candidate certificates; their
verification uses integers alone. The verifier reconstructs the
covering enumeration, every coefficient matrix, and the final
integrality obstruction.
