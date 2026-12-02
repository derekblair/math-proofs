# Exact rank of the hidden stationarity moment hierarchy

The [aggregate-flow obstruction](HIDDEN-AGGREGATE-FLOW-OBSTRUCTION.md) shows that degree-one stationarity need not preserve a balanced comparison. Here is an exact rank formula for every finite poset and reference extension. It determines precisely when the moment tests recover the full uniform-extension law, which is stronger than merely recovering a balanced comparison.

## Realization as a cone of a graphical arrangement

Let A contain the hyperplane u_i=u_j for each comparable pair of P and for each hidden incomparable pair (nonconsecutive in the fixed reference order). Do not include the remaining adjacent incomparable pairs. The strict order cone K={u_i<u_j for i<_{P}j} is a cone of A. Its chambers are exactly the realized hidden signatures: a hidden orientation occurs from a total extension iff strict values realizing all oriented comparisons exist; ties between coordinates not recorded in the arrangement can be perturbed away. Comparable Heavisides are constant on K.

An interior flat is an intersection of equality hyperplanes that meets this open cone. Equality components form a partition; it meets K iff contracting them in the comparability digraph of P gives an acyclic loopless digraph. In particular comparable hyperplanes cannot themselves define an interior equality. Its codimension is the number of merges of equality components. A forest of hidden comparisons generates each interior flat, and a hidden forest of pairs is shattered iff its equality flat meets K: a P loop or quotient cycle can be made a directed cycle by appropriate orientation along tree paths, and a loopless acyclic quotient precludes any cycle from any forest orientation. Consequently the maximum codimension equals the hidden VC dimension d_*.

## Stationarity equation rank

Write H for the finite hidden signature set and let W_d be the span, over the rationals, of restrictions to H of multilinear monomials through degree d. By [Dorpalen-Barry's Varchenko–Gel'fand theorem for a cone, Theorem 1](https://arxiv.org/abs/2104.02740), the Hilbert series of this degree filtration is
```text
Σ_{interior flats X} |μ(V,X)| t^{codim X}.
```
Here μ is the Möbius function of the intersection poset restricted to interior flats, starting at ambient V. Its highest nonzero degree is the maximum codimension: these lower intervals are the usual corresponding geometric lattice intervals, whose Möbius sign is alternating and nonzero. This is an application of a published algebraic result, not a new claim about Varchenko–Gel'fand theory.

On the connected hidden quotient let L be the generator that proposes a swap across each coordinate contact, with rate equal to the number of gate assignments divided by the source fiber size. Its kernel is the constants, by the finite maximum principle. The stationary law π_h is proportional to the true fiber size by detailed balance along every edge. Since constants belong to W_d, the rank of the linear equations E_ν Lf=0 for all degree≤d tests is exactly dim(W_d)−1. Normalization is independent of those equations since π annihilates every Lf but is not orthogonal to the constant. Thus the dimension of normalized signed solutions, and of the local positive feasible set around π, is
```text
|H| − Σ_{interior flats X: codim X≤d} |μ(V,X)|.
```
In particular d_* is the **exact** minimum degree forcing genuine global stationarity, not just an upper bound. Examples with d<d_* have arbitrarily small positive nonuniform perturbations; this does not say such perturbations are all-extreme. For the antichain n≥4 the hidden arrangement corresponds to the connected complement of a path, so d_*=n−1. Thus even near-full degree cannot recover the exact law in all posets, although the antichain itself has plenty of balanced pairs.

For the six-element first-moment counterexample, the graded dimensions are (1,7,17,15,1). The normalized degree-two stationary affine set has dimension 41−(1+7+17)=16; degree three leaves dimension one; degree four forces the true law. None of this implies that degree two can or cannot already force some balanced pair.

The exact finite replay independently enumerates realized orientations, contracted equality flats, Möbius values, and evaluation matrix ranks over two primes. It verifies 430 posets and 4,228 graded-rank comparisons. The general rank proof rests on the cited theorem, not on the finite replay or a Lean formalization.
