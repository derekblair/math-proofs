# Exact counting with general bounded-coefficient gap forms

**Theorem.** Supply h anchors in an explicit poset, with the
remaining undirected Hasse components of size at most s.
Let the input specify integer interval constraints on
arbitrary signed linear forms in the h+1 anchor-gap
occupancies, with coefficient magnitude at most M.
Then exact counting of satisfying linear extensions is
deterministic fixed-parameter tractable in h+s+M.
No total-unimodularity hypothesis is needed. The bit sizes
of the interval endpoints are not part of the parameter.

The new ingredient is a zero-weight saturation of arbitrary
nonnegative integer configurations. It extends the
[TU result](TU-GAP-COUNTS.md) without trying to prove that
an arbitrary system has integral feasible gap vectors.
Fractional feasible margins can persist in the enlarged
configuration, but their artificial completions have
coefficient zero at the target weights.

## Evaluation lemma for nonnegative configurations

Let A be a finite matrix of nonnegative integer columns,
each nonzero, with rational column weights x. Write

```
        Z_A(b;x) = sum_{u>=0, Au=b} product_j x_j^u_j/u_j!.
```

For fixed A, this can be evaluated in
f(A)·poly(sum_i b_i, bitlength(x)) exact bit time, for
nonnegative integer b. The running time is polynomial in
the **value** of the margins, not their logarithms.
No homogeneity or original normality of A is assumed.

Choose a maximal independent set of rows, verify that b
obeys their dependencies, and project onto those rows.
This preserves the column lattice, cone membership,
fibres, and positivity of nonzero columns. If b is not in
the cone intersected with the column lattice L, return zero.

Adjoin a fixed finite set of extra columns in the saturation
cone(A) ∩ L. To construct it without a Hilbert-basis oracle,
take any lattice point in this cone and write it as a
nonnegative real combination on an independent set of
original columns. Subtract each integer part of its
coefficient. The remainder is an integer point in L, lies
in the cone, and is coordinatewise at most the sum of all
original columns. Add every nonzero such bounded point,
with target weight zero if it is not already a column.
The resulting A' generates exactly cone(A) ∩ L. This is
a constructive version of semigroup saturation. The same
fractional-coefficient computation gives a path to b:
the integer parts use original columns, and the remainder
uses one of the finitely many added columns if nonzero.

The precomputation is parameter-only. For cone membership
and decomposition enumerate independent column bases and
solve their bounded-dimensional square systems exactly.
For lattice membership choose one nonsingular column
matrix B. The quotient by B Z^d is finite; the fractional
parts of B⁻¹ times the original columns generate exactly
the required residue subgroup. Enumerate that finite
subgroup once, and test the fractional residue of B⁻¹ b.
All new weights are zero. Thus in Z_(A')(b;x,0), every
term using a new column disappears and the original
polynomial is recovered exactly, even when b is a hole
of the original semigroup.

## Contiguity with no homogeneity assumption

The previous homogeneous proof used the usual positive
normal contiguity isomorphism. For nonhomogeneous A', use
the general criterion in
[Schulze and Walther, Remark 3.7 and §1.1–1.2](https://agag-mschulze.math.rptu.de/download/ekdi.pdf).
Their setup only requires a pointed semigroup spanning its
ambient lattice; one may express A' in a basis of L for
that theorem. Such a row-coordinate change leaves the
Euler ideal and the fibre polynomial unchanged, so the
algorithm itself keeps the original nonnegative coordinates.

For clarity, here is why none of the path parameters can
hit the obstruction in that criterion. For column a_j
and a primitive integral supporting form F of a cone facet,
normality implies that a degree in the quotient
S_A'/⟨partial_j⟩ must come from a semigroup point c for
which c−a_j leaves the cone. For some facet we have
0≤F(c)<F(a_j). The paper grades partial_j negatively,
so the complex Zariski closure of these quotient degrees
is contained in the finite union of hyperplanes
F(z)=−l, 0≤l<F(a_j), over the facets. Hence
the translate a_j+qdeg(S_A'/⟨partial_j⟩) is contained in
hyperplanes with strictly positive facet level. It cannot
contain −b when b is in the cone. Remark 3.7 therefore
gives the right-multiplication contiguity isomorphism
from b to b+a_j on Euler–Koszul homology, in particular
on its zero-th (GKZ module) term. This uses the general
pointed result, not a homogeneity assumption borrowed from
the regular case. The modules remain holonomic.

Now use the [same rational moment backend](MACAULAY.md).
Euler derivative equations depend on A'alpha, even when
two equal images have different derivative orders.
Group all images obtainable at each finite truncation;
toric derivative equalities still hold. The specialized
Weyl basis argument and controlled membership-certificate
degree bounds use derivative order, not homogeneity of A'.
They still imply a parameter-only depth at which all
requested derivatives are forced over Q(x). Deterministic
pole avoidance and interpolation work as before. The only
change is the interpolation degree bound: each nonzero
column has total coordinate mass at least one, so any
fibre monomial has total degree at most sum_i b_i,
not necessarily the number of steps in the chosen path.
The path length is separately at most this mass.

## Application to arbitrary bounded signed gap forms

For a fixed legal anchor order, express every outside
component as its bounded-degree gap polynomial as in
[the main theorem](README.md). If R is a signed row
with coefficients in [−M,M], replace its measured
quantity R a by R a+M D, where D is the total outside
size. Its complement is M D−R a. The two slacks encode
the upper target U+M D and the lower complement target
M D−L. Both monomial column contributions are
nonnegative. Clip interval endpoints to [−M D,M D]
before making these targets. Use primes p>max(n,2M n)
and the same mirrored sign pairs of total p−1. Each
pair contributes constant −1 modulo p, so the
existing Wilson calculation is unchanged apart from
a known sign. All target coordinates are strictly below p.

The resulting nonnegative configuration may be nonnormal
and nonhomogeneous after saturation, which is why the
general evaluation lemma is used. Merge duplicate rows,
then their number is at most (2M+1)^(h+1). All column
sizes and coefficients, including those of saturation,
are bounded in h+s+M. Because the clipped target margins
are polynomially bounded in the explicit input size
times that parameter, exact residue evaluation and CRT
give the stated FPT bound. Negative answer due only to
fractional gap feasibility is handled automatically: the
power-series fibre may have artificial completions, all
of which vanish at zero added weights.

## Verification and scope

Pinned Lean checks the interpolation degree bound without
homogeneity. The exact saturation replay checks 85 literal
fibres across five configurations, including ten zero-weight
holes and eight direct rational transport cases with
nonhomogeneous configurations. Independent bounded signed
gap replay checks 120 posets against literal labelled
linear extensions (283 prime checks in the current
deterministic suite) and includes an explicitly fractional
non-TU fixture with no integer feasible gap vector. The
pinned log records the exact counters.

The bounded-coefficient frontend is
`python3 bounded-gap-forms.py input.json`, with
`predecessors`, `anchors`, and signed `constraints` rows.
The algorithm can have a very large parameter-only cost.
The poset replay checks the signed residue reduction
independently and is not an end-to-end runtime benchmark
of large augmented configurations. The arbitrary
pointed contiguity and full bit-time proof remain
written, not completely formalized in Lean. No priority
claim is made.
