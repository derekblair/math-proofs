# An executable rational moment backend for normal configurations

The [vertex-integrity theorem](README.md) proves deterministic exact
fixed-parameter time using specialized Weyl bases. This companion
implements an alternative backend. It needs only integer column
sums, rational Gaussian elimination and interpolation at run time.
The specialized Weyl bases still give a parameter-only proof that
the executable search stops. They do not need to be found or
represented in the implementation.

## Euler and contiguity equations as finite linear algebra

Let A be the fixed normal homogeneous configuration, with
nonnegative nonzero columns a_j. Let Z_b be its ordinary
A-hypergeometric polynomial. Fix rational weights x. For a
derivative multi-index alpha, define

```
  U_b(gamma) = (partial^alpha Z_b)(x),  gamma = A alpha.
```

This is well-defined by the toric binomials (or directly by
differentiating the defining polynomial). Homogeneity gives
the same |alpha| for every representation of gamma.

Differentiating each Euler equation by partial^alpha gives
the following linear equations, with i indexing the rows of A:

```
  sum_j A[i,j] x[j] U_b(gamma+a_j)
       + (gamma[i]−b[i]) U_b(gamma) = 0.
```

For a step from b to b+a_j, the available previous values also
give U_(b+a_j)(gamma+a_j)=U_b(gamma). We generate unknowns for
all column sums of degree at most B+1 (degree measured by the
homogeneous functional), include the Euler equations up to
degree B, and carry and request previous derivatives through
degree D. We use B=2D+2 and start from b=0, where only the
zero-order value is nonzero and equals one.

At each specified x, solve that finite rational system. It is
consistent: the actual next Z polynomial satisfies the Euler
identities and all fixed contiguity values. Report a next
vector only if each requested derivative is forced, meaning
its value does not depend on any free variable after elimination.
Otherwise report a failed evaluation point or increase D.
[Lean's row-forcing lemma](RowForcing.lean) checks that any row
certificate for a requested coordinate gives its exact value.
There is no assumption that the full finite linear system is
nonsingular.

## Why some parameter-only D is sufficient

Use the specialized Weyl Gröbner bases of the main proof over
Q(x), not a single generic basis in b. There is a parameter-only
bound C on their degrees and on degrees of their membership
certificates in the original toric and Euler generators.
For the latter, retain representations while running the
left S-polynomial algorithm. Its parameter-bounded number
of additions and normal-form reductions, with bounded-order
operator multipliers, immediately bounds the representation
degrees. It is enough to consider any fixed admissible graded
ordering. This argument includes arbitrary b on the positive
semigroup, its boundary, and zero.

Take D above the standard-basis orders and C plus the
maximum original generator order. Normal reduction of a
derivative of order at most D+1 expresses its basis coordinates
by a linear combination of original differential equations.
The reducing multipliers never have derivative degree more
than D+1. By the certificate bound, these equations need
Euler derivatives and monomial terms no higher than B+1
once D exceeds the parameter-only bound.

In particular, the finite equations encode the normal form
of every old basis derivative followed by partial_j in the
new system. The corresponding contiguity matrix is invertible
over Q(x) by the normality theorem used in the primary report.
As the old basis derivatives are among those carried, the
equations force the new basis values. The equations also
encode the normal form of every requested new derivative
through order D, so all these values are forced over Q(x).
Any appearances of derivatives in a toric equality are already
identified by the A alpha grouping; no separate toric generator
enumeration is needed by the executable.

## A deterministic exact fallback with explicit bounds

At fixed D let H be the number of unknowns. For each step,
let r be the generic rank of its coefficient matrix over Q(x).
A nonzero r-minor is a polynomial of total degree at most H
(the Euler entries are affine in x). The algorithm need not find
such a polynomial. It suffices for one to remain nonzero at a
samplepoint: all larger minors of the coefficient matrix,
and of the matrix with any requested coordinate row adjoined,
vanish identically. Hence if a generic coordinate is forced,
it remains forced at every such full-rank samplepoint. This is
a row-space statement independent of the known previous values.

For target weights x⁰ use x_i(t)=x_i⁰+t^((H+1)^(i−1)).
As in the main report nonzero degree-H determinants do not
vanish identically on this curve. Write E for its maximum
exponent and ell for the number of contiguity steps. Each
step can have at most H E bad integers; at most ell H E
integer samplepoints fail anywhere along the whole path.
The final Z has degree ell before substitution, and degree
at most ell E afterwards. Thus among the first
1+ell E+ell H E positive integers there are enough successful
samples to interpolate at t=0, at every D above the
parameter-only bound. An unsuccessful attempt at smaller D
may simply terminate the finite search at that depth.
Each successful sample, at any D, is exact, and any full
set of samples suffices by the same polynomial degree bound.

This proves termination of marching over D=1,2,… and the
claimed absolute polynomial exponent in ell and input bit
length. At least one D≤f(A) suffices. Every matrix size and
the interpolation degree factor E then depend only on A.
At chosen t the bit sizes of matrix entries are logarithmic
in t and the current b, times a parameter-only constant.
Rational solving with constant-size coefficient matrices
adds at most that many bits per step (via determinants
and a common denominator); interpolation is likewise
exact and bit-polynomial. In practice the program first
tries the desired weights directly for each attempted D.

The exact executable is [moments.py](moments.py). Its
interpolation fallback may have a very large parameter-only
cost; the implementation does not claim practical speed
for large configurations. The [independent whole-poset
replay](end-to-end.py) tests the direct transport path
only, under an explicit depth bound, and compares returned
CRT counts to a separate ideal-counter. It covers five
explicit posets and 13 prime reconstructions, including
repeated size-two components and zero monomial weights.
The generic exact backend further matches 20 literal
quadratic targets, seven with zero weights. The polynomial
root-avoidance proof and Weyl membership bounds are written,
not fully formalized in Lean.

For the complete explicit-poset frontend, invoke
`python3 count-integrity.py input.json` from this directory,
where the JSON input is a list of nonnegative predecessor masks
(one bit per vertex). It computes the transitive closure and Hasse
graph, finds an optimal integrity separator by bounded branching,
builds the exact component polynomials and all anchor-order fibres,
uses the deterministic rational backend, and reconstructs the count.
The replay checks optimality of its separator against every vertex
subset on 1,099 small order DAGs. On a nontrivially connected labelled
7-element fixture with three residual pairs, it finds the separator
without advice and returns the independent exact count 288.
