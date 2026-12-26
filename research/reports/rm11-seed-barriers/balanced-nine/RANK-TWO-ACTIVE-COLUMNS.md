# The distance-138 case forces a three-flat of Walsh zeros

For the normalized anisotropic rank-two, weight-192 profile,
[the preceding bound](RANK-TWO-RADICAL-OBSTRUCTION.md) leaves six
triples ((t,m,d)), and sets (s=t+m/4in{3,4,5}).
The additional constraints here force (h_2ge6) for all six triples.
At distance 138, they force exactly (h_2=8) and (h_0=8). The zeros
in the active-zero radical frequency coset therefore form a linear
three-flat. No distance or triple is eliminated entirely.

## Signed moments of a sparse active column

For the three nonzero active indices (a), write
(J_a(z)=sum_x(-1)^{acdot x}u(x,z)) over the integers and
(D_a(z)) for its centered ternary reduction in ({-1,0,1}).
Let (k) be the number of magnitude-four terms of (H_6J_a).
All its other coefficients have magnitude 12. Parseval gives
(sum J_a^2=144-2k). If (N=|operatorname{supp}D_a|) and
(S=sum_z J_a(z)D_a(z)), the required pairs ((N,S)) for small
(k) are:

| (k) | Possible ((N,S)) |
|---:|:---|
| 0 | (0,0) |
| 1 | (64,4) |
| 2 | (32,-4) |
| 3 | (48,-6), (48,12) |
| 4 | (16,4), (64,-8), and (40,(S)) for (S=-20,-11,-2,7,16) |
| 5 | (N=32,44,56); the replay imposes no condition on (S) |

To see this, take signed characters (e_i) for the (k) low
frequencies. The ternary (D_a) is the centered lift of (sum e_i).
For one term it is (e_1), and for two terms it is
(-	frac12(e_1+e_2)). For three terms it is
((sum e_i-3e_1e_2e_3)/4); the triple frequency is distinct from
all three low frequencies. For four terms it is
((-sum e_i+3sum_{i<j<l}e_i e_j e_l)/8).
The four low frequencies are either a parallelogram or affine
independent. In a parallelogram each triple hits the remaining low
frequency, with one common sign relative to its coefficient; this
gives the two pairs with (N=16,64). In the independent case the
triple frequencies are all distinct outside the low set and each
has magnitude-12 coefficient, giving the five values of (S) at
(N=40). The exact support census in the preceding report gives
the (k=5) sizes (the six-variable counts are one quarter of the
eight-variable counts, since a five-point support has affine rank
at most four).

If (k=1), the signed entries (J_aD_a) are (1,-2,4), since they
are congruent to 1 modulo 3. The equations for their total count,
sum, and energy are (64,4,142), so the counts are uniquely
(42,21,1), respectively. At the entry of magnitude 4, the
four-point table of (u) must be a signed character, and all other
local columns vanish. Therefore **at most one active column can
have (k=1)**: a second singleton would be nowhere zero.

In particular, if (h_2=4), the only new possibility beyond
((3,1,0)), already ruled out by minimum block support, is
((2,2,0)). With joint support size (jin{0,16,32}), the
numbers of blocks with 0, 1, or 2 active columns are
(j,64-2j,j). In the local table, let (z) count the first type
using ((4,16)), (y) the second using ((2,4)), and (x)
the third using ((3,1)). If (j=0) there are at least 128
nonzero entries in (u). If (j=16), the support and energy
conditions imply (Ege 2(160-|operatorname{supp}u|)), which
exceeds 48. If (j=32), they imply
(Ege |operatorname{supp}u|-64ge50).
The prescribed support (108+2s) and energy (8s+8) for
(s=3,4,5) violate all three cases. Thus (h_2ge5).

## Exact certificate for the next exclusions

There are only 81 possible four-entry spatial columns of (u).
Record for each the count 1, its weight, all four integer character
energies, the three ternary active indicators, and the three signed
products (J_aD_a). The 64 actual spatial columns are a
nonnegative integer combination of those vectors, with totals
given by (s,h_2,{k_a}) and the table of (N,S).
A nonnegative **real** combination is already impossible for
the certified cases below, so the argument does not rely on
integrality of black-box solver output.

- For (h_2=5), the sorted active support sizes must be
  ((0,1,4),(0,2,3),(1,2,2)). All their moment options are
  excluded for (s=3,4,5).
- For (s=5,h_2=6), all profiles are excluded by moments except
  that ((2,2,2)) needs joint support constraints. Such columns
  are affine hyperplane indicators, so their joint truth-vector
  distribution is uniform on an affine subspace of
  (mathbb F_2^3) with all three coordinate projections onto.
  There are thirteen such support distributions. All are excluded
  after appending the eight active-pattern count rows.

The 59 small integral Farkas vectors in the companion JSON are
verified by checking that each has nonnegative dot product with
every allowed local type and a strictly negative dot product with
the prescribed total. The standard-library verifier recomputes
the local types, candidate profiles, and affine support
distributions from scratch. Run
`python3 radical-column-certificates.py`. The table identities and
small auxiliary counts can be replayed with
`python3 radical-active-column.py`.

## Consequence at distance 138

For (s=5), we now have (h_2ge7) and (h_0+2h_2=24).
The option (h_2=7) would give (h_0=10), not a weight of
(mathrm{RM}(3,6)). The weights below 16 in that code are
(8,12,14) by the [Kasami–Tokura low-weight theorem](https://doi.org/10.1109/TIT.1970.1054545).
Thus (h_2=8,h_0=8). A weight-8 minimum-weight codeword in
(mathrm{RM}(3,6)) is the indicator of an affine three-flat,
and the origin is a zero of (U(0,cdot)), so this flat is
linear. This is a necessary condition only. No Lean verification,
external peer review, or general solution is claimed.
