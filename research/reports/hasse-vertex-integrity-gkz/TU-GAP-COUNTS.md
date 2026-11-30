# Exact anchor-gap counting under totally unimodular restrictions

**Theorem.** Supply a set of h anchors in an explicit poset,
such that the undirected Hasse graph off the anchors has
components of size at most s. Given arbitrary inclusive
integer bounds on the gap-occupancy statistics R a, the
number of satisfying linear extensions is deterministic
exact fixed-parameter tractable in h+s whenever R together
with the all-ones total row is totally unimodular. The input
bounds may be binary; there is no enumeration of possible
gap counts. The gap names are the slots in the linear order
of the supplied anchors. If desired, fix or filter the anchor
orders as a separate finite condition.

This is a theorem for the supplied anchoring and its residual
size; an arbitrary supplied anchor set need not be optimal
for graph vertex integrity. It generalizes ordinary rank
windows and consecutive gap sums. For a nonconsecutive
example, with four gaps one can simultaneously bound the
sum of occupancies in gaps {0,2}, the sum in {1,3}, and
an individual gap in each set. This is a laminar set
family after adjoining the total set and hence gives
a totally unimodular incidence matrix, despite the
nonconsecutive supports.

## Constraint encoding

A totally unimodular matrix has entries in {−1,0,1}.
Because the all-ones row is adjoined, no row can contain both
a +1 and a −1: their two columns would give a minor of
magnitude two. Thus each nonzero row can be sign-normalized
to a 0/1 row by reversing and negating its interval if
necessary. Intersect bounds on duplicate rows. The number
of retained rows depends only on d=h+1, even if the input
lists many duplicate constraints.

For the 0/1 row u, add measured rows for u·a and D−u·a,
where D is the total residual size. The upper and lower
targets U and D−L, clipped as usual, are encoded by the same
[complemented signed Wilson slack](RANK-WINDOWS.md).
Both added slack pairs contribute constant sign, rather than
reweighting terms by the amount of slack. The base gap
capacities remain p−1, for a prime p>n. All target coordinates
are below p after clipping.

## Normality on every cone point

For any nonnegative **real** feasible allocation to an
integer margin vector of the augmented configuration, let
a be the total mass in the original gaps. It obeys the
integral constraints

```
    0 ≤ a_i ≤ B_i,    sum a_i = D,    L_j ≤ (R a)_j ≤ U_j.
```

Here the prescribed type multiplicities determine the
integer D. The paired slack margins impose integer bounds
on the measured mass, or equivalently on its complement.
The displayed polytope is nonempty and bounded. At a
vertex, pick a full set of independent active constraints.
Its square matrix is a submatrix of R and the total row,
with possible unit rows for the box constraints and
negations. It is unimodular: adding unit rows, negating
rows and repeating rows preserve total unimodularity.
Cramer's rule supplies an integer vertex, since a nonzero
active determinant is ±1 and the right-hand side is
integral. This is the standard integrality argument of
[Hoffman and Kruskal](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/kruskalhoffman.pdf).

Distribute the integer masses from that vertex into
individual component demands using the complete monomial
columns, then fill original gap slack and all measured
slack pairs to the exact integer totals. This yields an
integer allocation for the original cone point. The
lattice and height arguments from the rank-window proof
are unchanged. Thus the enlarged GKZ configuration is
normal and homogeneous.

For the actual counting target, a feasible integer point
can be found by enumerating the possible full active
matrices and solving them exactly. Their number is a
function only of h after merging rows; the work in the
given bounds is polynomial bit time. A valid vertex can
include the nonzero total row in the chosen basis, so
enumerate only d−1 additional active constraints. In the
implementation all minors can also be checked directly
after duplicate removal; no unverified TU black box is
assumed. Construct the column path and use the same
[deterministic contiguity and CRT backend](MACAULAY.md).

## Exact replay and scope

The supplied `verify-tu-windows.sh` checks a Lean theorem
for the integer active-system solve at determinant ±1.
The Python replay checks 100 integral-vertex problems
against all integer grid points and 120 labelled posets
with nonconsecutive-gap constraints against literal
linear extensions, including 420 prime checks and 1,086
feasible column paths. It also tests rejection of the
three-row triangular minor of determinant two. The
graph-to-machine theorem is a written proof, not an
end-to-end Lean formalization or a runtime benchmark.

To use the exact reference frontend, run
`python3 tu-windows.py input.json`. The JSON object uses
`predecessors` (the bitmask list), `anchors` (vertex
indices), and `constraints` (entries `[row,L,U]`).
