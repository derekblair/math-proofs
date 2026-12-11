# The rank-four quadratic forces full affine rank of the ternary defects

This sharpens the [rank-four case](RANK-FOUR-COSET-CENSUS.md) of
Lou–Xu–Wang Open Problem 1. In the anisotropic rank-four profile,
the signed defect spectrum has full affine rank eight, even
though the quadratic residue has rank four. This fact is a
short Walsh argument with no enumeration. In combination with
an exact integer replay it eliminates every profile with fewer
than 12 defects. It does not close rank four or the full problem;
no claim is Lean-verified.

## A rank obstruction from the four-space

Use the earlier notation, with sign sigma=(-1)^Q, with
h the centered ternary inverse of delta, and with epsilon the
dual bent sign table supported on the spatial four-space L.
Since H(sigma) is 64 epsilon there, h=v off L and
h=v-epsilon modulo 3 on L. Define a sign table lambda on
L by
```
lambda = (2(v-h)+epsilon)/3
```
and extend it by zero. This is a sign table, not a division
in F3: when v=-epsilon we have h=epsilon and lambda=-epsilon;
when v=0 we have h=-epsilon and lambda=epsilon; when
v=epsilon we have h=0 and lambda=epsilon. In particular
lambda differs from -epsilon exactly at the deletions and flips.
Over the integers,
```
2 V = 2 Hh - 4 sigma + 3 H(lambda).
```
If Hh(a,b)=0 then V=2 sigma modulo 8 implies
H(lambda)(a,b)=8 modulo 16. Because lambda is supported
on L, its transform depends only on the four active
frequency coordinates a. The four-variable transform of its
sixteen signs has total squared energy 256. At most four of
its sixteen entries can have magnitude at least 8. Thus at
most four active frequency cosets contain **any** zero of Hh.

If delta's support lies in a proper affine subspace A, the
centered inverse h transforms by a fixed sign along each
direction orthogonal to A's linear span of differences.
Therefore Hh is supported in A. Its size is then at most
128, and at most eight active frequency cosets of size
sixteen can lie entirely in A. This would give at least
eight cosets with a zero of Hh, a contradiction. This proof
uses only the separate Walsh congruence for V, not a combined
cap on U and V.

## Consequences and exact replay

At least nine defect points are required for affine rank
eight, and their number m is even. For m=10 the possible
output weights of a full-rank signed ternary spectrum are
130, 157, 166, 169, 172, 175, 184, 211. The required output
weight 151-3w is absent for all surviving m=10 profiles
(the earlier census leaves only w=1). Hence m>=12.

For m=12, classify the output also by the signed integer
inner product E=<h,H(delta)>. Choose a full affine basis of
the twelve points and make its signs positive. An affine
frequency map or signed character induces the same signed
permutation on both inverse transforms and preserves E.
The exact census checks 35,152 normalized cases and gives:
 
| Output weight | Possible E |
|---:|---|
| 150 | -36, 0, 72, 432 |
| 147 | 66, 444 |
| 141 | 396 |

By Walsh symmetry E=<Hh,delta>. At a defect frequency
sigma(Y+2) equals 4 delta, and Hh equals sigma(Y+2)
minus three halves of H(lambda). If n2 and n-6 are
the two low counts in one active coset, then
```
E = 4m - 3 sum_a [H(lambda)(a)/2] sigma(a) (n2(a)-n-6(a)).
```
The absolute value of the sum is at most 8m. This
already excludes the listed E=396, 432, 444 when m=12.
For the other listed values, the coset histogram
convolution checks the exact signed inner product, not just m.
Over all defect counts the combined replay now leaves
4,989 v restrictions and 29,521 signed restriction
pairs on L. No t=5 profile remains; t=6 can only have
(t,w,m)=(6,0,12) or (6,1,12). The possible half-distances
remain 144, 146, 148.

Compile `radical-weight-energy-by-rank.cpp` with C++20
and run with arguments `10 8` and `12 8` for the
weight and inner-product tables. Compile and run
`rank-four-fullrank-census.cpp` for the combined replay.
