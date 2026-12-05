# The anisotropic rank-four case cannot have half-distance 148

In the rank-four, weight-160 profile of Lou–Xu–Wang Open
Problem 1 only **half-distance 146** remains. At distance
148 the [parity result](RANK-FOUR-REMAINING-PARITY.md)
forces even occupancy in every spatial fiber. This note
excludes the even case. It is an exact computer-assisted
partial result, not Lean verification or a solution to
rank four or the general problem.

## The defects form the signed graph of a map

The prior census requires t=0,m=16. Since every Y coset
contains a singleton defect of value 2, the signed ternary
spectrum delta is supported on the graph (a,d(a)), with
coefficient sigma(a) at that graph point. For each radical
spatial coordinate z, let s_z(a)=sigma(a)(-1)^(z dot d(a)).
The active spatial row of the centered inverse h is
exactly the centered ternary lift of H4(s_z). Off z=0
it equals v. At z=0 it is epsilon and v is -epsilon.

By the singleton-coset calculation, all four-variable
Walsh magnitudes of each h row are two or four. The
checker enumerates the 2,048 Boolean sign classes modulo
an affine phase on the active four-space. Multiplying a
sign by an affine phase only translates or negates its
centered transform and preserves the condition.
The exhaustive local census gives exactly:
 
| Weight of the h row | Degree of its sign phase | Classes |
|---:|---:|---:|
| 4 | 2 | 35 |
| 10 | 3 | 840 |
| 16 | 2 | 28 |

## An affine four-space in the Boolean sign bank

The sign phases of the s_z form the affine space
q+W modulo affine phases. Here W is the span of the
four coordinate functions of d after quotienting by
affine functions. The earlier full affine rank of delta
forces dim W=4: a nonzero linear combination of these
coordinates that was affine in a would put the graph in
a proper affine hyperplane. No admissible phase has
degree four, so W lies in the ten-dimensional space of
quadratic and cubic coefficients.

Let r be the dimension of W's cubic projection. The
number n6 of u rows with weight six is 16-2^(4-r),
because precisely cubic phase classes produce centered
weight ten. The number n12 of u rows of weight twelve
satisfies 2 n12+n6=18 (total occupancy 108). Thus r=4 is
impossible by parity; r=3 is impossible because then only
two rows are quadratic, one of which is the distinguished
row with u=0, while n12 would need to be two.

For r=0,1,2, enumerate the intersection W0 with the
quadratic space by binary reduced row echelon form.
First check its q-translate has the required numbers
of both allowed quadratic types. Then take every cubic
image subspace, choose its echelon basis, and lift each
basis vector by an arbitrary quadratic offset modulo W0.
This parameterization covers every W with these kernel
and image spaces. Require its nonquadratic phase classes
to be in the local sign bank.

No quadratic intersection at r=0 or 1 meets the necessary
counts. At r=2 there are 110 admissible quadratic intersections.
The lift enumeration leaves 193,840 candidates. Coordinate
changes in the radical variables allow any basis of W.
The affine parts of the four functions of d may be set
to zero: their linear parts induce a spatial shear
x -> x+A z and their constant parts a common character
on each spatial row. These preserve v at z=0 and merely
permute radical frequencies within each active Walsh coset.
Thus they cannot change the cap or the residue on V.

## Final exact spectrum

For every candidate build h from the sixteen ternary
rows, negate its z=0 row to obtain v, and recompute all
256 integer Walsh values. Test every value of sigma(a)V(a,b)
against {-14,-6,2,10}. **None** passes. This tests only v,
so no assumption on unconstructed signs of u is required.
The verifier cross-checks a deterministic sample of its
fast transforms by direct character sums.

Replay:
```sh
g++ -O3 -std=c++20 rank-four-distance148-even.cpp -o /tmp/rank4-d148
/tmp/rank4-d148
```
