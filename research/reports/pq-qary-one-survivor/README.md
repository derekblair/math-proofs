# Exact polynomial decision for one survivor over arbitrary finite alphabets

Consider the ideal pure-phase disclosure game. Independent secrets
are uniform in finite alphabets of sizes d_i; the phase group is
the product of the cyclic groups of those sizes. The pure side
ensemble has product spectral probabilities
P(z)=∏_i p_i(z_i), given as explicit rational per-coordinate tables.
The strategy may query all but one coordinate, choose the survivor
with joint quantum processing, and must guess the remaining symbol.

**Theorem.** Whether perfect guessing is possible can be decided
in time polynomial in the total size of the rational tables.
The algorithm does not enumerate the Cartesian product of symbol
vectors or its quantum state space. This is an ideal decision result,
not a deployed protocol or a synthesis algorithm for the measurement.

The [prior sequential reduction](../pq-sequential-pure-disclosure/SEQUENTIAL.md)
extends from bits to cyclic groups. In uniform finite dimension the
Fourier coefficients have constant modulus; measuring one coordinate
computationally, then summing its possible answers, projects the
spectral marginal onto the other coordinates by partial trace.
The same reference-marginal coupling and affinity upper bound
therefore match a one-batch diagonal phase-covariant strategy.
For perfect guessing, the spectral law must split into subdistributions
w_i of masses λ_i with survivor i marginal equal to λ_i/d_i
on each symbol. This is also sufficient by orthogonality after the
diagonal filter. A fixed allowed survivor subset just restricts
the available indices in the tests below.

## An implicit Hall-flow criterion

Think of an atom z with supply P(z), routed to one of the cells
(i,z_i). The cell (i,a) requires demand λ_i/d_i. The flow may
split the supply fractionally over several cells. Total supply
and demand are both one. For a cell set specified by symbol sets
A_i, its total demand must be at most the total atom mass adjacent
to at least one selected cell. The capacitated bipartite Hall
criterion (equivalently max-flow/min-cut with infinite atom-cell
capacities) is necessary and sufficient. Product probabilities give
the exact implicit inequalities:

```text
λ_i ≥ 0,   Σ_i λ_i=1,
Σ_i λ_i |A_i|/d_i ≤ 1−∏_i (1−p_i(A_i))
      for every choice of A_i⊆alphabet i.
```

Necessity follows by summing the allowed incoming flow into the
chosen cells. For sufficiency use source-to-atom capacities P(z),
infinite atom-to-incident-cell capacities, and cell-to-sink capacities
λ_i/d_i. A finite separating cut is an atom-neighborhood Hall
constraint on the sink side; capacity at least one for every cut
forces saturating all demands. This flow is only a proof of
equivalence; the algorithm never materializes the atom graph.
Zero probabilities and zero branch weights are allowed.

## Strong separation without enumerating atoms

For fixed λ satisfying the simplex constraints, let U range over
subsets of the explicit cells. Their coverage mass is the probability
that an atom is incident to at least one chosen cell. It is submodular:
the indicator is an OR over the cells and has diminishing returns
pointwise. Subtracting the modular demand keeps it submodular.
The product formula evaluates this function by exact rational
arithmetic in polynomial bit size. Using the
[Iwata–Fleischer–Fujishige submodular minimization algorithm](https://arxiv.org/abs/math/0004089)
finds a violated Hall inequality, or certifies all of them at once.
This is a strong separation oracle. Every defining inequality
has coefficients of polynomial bit length in the explicit input,
so [exact strong separation/optimization for rational polyhedra](https://link.springer.com/book/10.1007/978-3-642-78240-4),
§6.4, decides nonemptiness of the bounded rational feasible region
in polynomial time, including lower-dimensional cases.

For fixed n an elementary alternative is to sort each p_i and only
test its smallest-mass prefix at every possible cardinality |A_i|.
It minimizes the coverage RHS at those fixed cardinalities.
This yields an explicit LP with ∏_i(d_i+1) inequalities rather
than a separation algorithm. That can be exponential in n, so the
strong oracle is needed for the stated general bit bound.

The binary largest-atom criterion does **not** extend even to two
ternary symbols. Let both spectra be (49/100,49/100,2/100).
The largest product atom is 2401/10000<1/3. But choose the rare
symbol in each cell: the Hall demand is always 1/3 and its
coverage supply is 99/2500. All atoms are strictly positive.
Thus perfect guessing is impossible despite the largest-atom bound.

The finite replay compares the exact implicit Hall slack with
expanded rational flow on small random instances. It tests
the reduction, not polynomial runtime of an implemented ellipsoid.
Lean verifies basic coverage and the rational counterexample only.
No statement about real encryption, mixed-state side information,
or first publication is made; direct Google results were unavailable.
