# Recovering a pentagon profile by neighborhood majorities

This is a structural sufficient condition for a sparse half in a weighted triangle-free graph. It is not a general bound or a solution to Erdős #128. The argument is written, not Lean-verified. The [companion replay](check-c5-majority-closure.py) checks the example and the closure rule with exact integer arithmetic.

## Closure lemma

Let G be loopless and triangle-free with nonnegative vertex masses summing to one. Fix any five positive-mass reference sets T₀,…,T₄. They may overlap. Indices are modulo five. Let Mᵢ contain every vertex adjacent to strictly more than half the mass of Tᵢ, and let Lᵢ = Mᵢ₋₁ ∩ Mᵢ₊₁.

Each Mᵢ is independent: any two vertices in Mᵢ share a neighbor in Tᵢ, by strict majority. Assign each vertex of L = ∪ᵢLᵢ any label i for which it lies in Lᵢ. If two labels are equal or nonconsecutive, their pairs of neighboring labels have a common index j. Hence the two vertices belong to the same independent set Mⱼ. This proves that G[L] maps homomorphically to C₅.

Write q for the mass of L. For q ≥ 1/2, normalize the masses on L and apply the fixed-mass pentagon bound from this report series at mass 1/(2q). This gives an absolute half with unordered edge cost at most

    q² max{ (5/(2q) − 2)/25, (1/q − 1)/4 }
    = max{ q/10 − 2q²/25, q(1 − q)/4 }.

Missing edges only reduce the cost. In particular, q = 1 gives the conjectural 1/50 bound. The cutoff q ≥ (25 + √119)/40 suffices for 253/10000: it lies above 15/17, where the first term is larger and is decreasing. This depends on the enlarged set L, not on the mass of the original classes.

## Separation from single-cycle anchoring

Take five vertex classes V₀,…,V₄ with five equally weighted vertices per class. Between consecutive classes put every edge except matching-index edges; use no others. Each pentagon projects bijectively onto C₅: its five increments are signs whose sum is an odd multiple of five, hence all agree.

For each pentagon, take its roots rᵢ in Vᵢ and let Tᵢ = N(rᵢ₋₁) ∩ N(rᵢ₊₁). Then Tᵢ lies in Vᵢ and has three or four members, with four exactly when the two indices agree. Each root index occurs at most twice, as adjacent roots have different indices and C₅ has independence number two. There are therefore at most two equal-index pairs, so every rooted core covers at most 17/25.

But every vertex of Vᵢ sees all but at most one member of each of Tᵢ₋₁ and Tᵢ₊₁. Those sets have at least three members, so both neighborhoods are strict majorities. Thus all vertices are recovered for every pentagon. The replay checks 1,020 admissible root tuples (one orientation), with core masses from 15/25 to 17/25, and 3,081 exact weighted no-forbidden-edge tests on other triangle-free graphs. This illustrates the difference between the certificates. It is not a counterexample or an extremal construction.

## Open step

The new sufficient condition gives a necessary constraint on any counterexample. It involves conditional degree tails rather than the six-vertex density of a direct two-neighbor extension. The next step is a bounded-order polynomial witness for a large recovered mass. No global numerical result or priority is claimed. For prior work and the problem statement, see [Razborov, More about sparse halves in triangle-free graphs](https://arxiv.org/abs/2104.09406).
