# Sharp four-label serial obstruction, by balanced temporal returns

This is an exact small-case result inside the temporal approach to
[Cao–Qi–Wang Question 11.2](https://arxiv.org/html/2611.34013v1#S11).
In the [serial model](SERIAL-EXCHANGES.md), exactly **six** strictly
negative cycle layers are possible on four labels. The original
packing and width problems remain open.

## Fractional and unit return certificates

For any finite cyclic sequence, let each switch arc have an unknown cost.
We ask for negative total cost on each layer cycle and nonnegative cost on
all same-label temporal returns. A positive scaling lets us require each
cycle sum to be at most −1.

Write the inequalities as C_t·cost ≤ −1 for layer cycle incidence
vectors and −R·cost ≤ 0 for temporal return incidence vectors.
Farkas gives infeasibility exactly when nonnegative return weights
balance each layer: every switch in layer t has common aggregate weight
λ_t, with some λ_t>0. Indeed the total cost of the packing is then
nonnegative by returns and negative by positively weighted cycles.
Conversely, the Farkas multipliers must cancel each switch cost
and yield a negative right side, which gives precisely such a balance.
Normalize Σλ_t=1 if desired. This has a polynomial-size representation
as a k-commodity flow in the layered DAG, with each commodity restricted
to starting/ending at its own label. Waiting arcs are unconstrained.
Flow decomposition recovers the return packing.

A **unit** certificate partitions all switches of some nonempty selection
of layers into same-label temporal returns, using every chosen switch
once and every unchosen switch zero times. Returns need not be
vertex-disjoint or track a single permutation. They therefore can certify
more than the whole-permutation product condition.

## Exhaustion on four labels

There are 20 nontrivial simple cycles on subsets of the four labels.
Discard any chronological subword whose full permutations multiply to
identity, since it already supplies a balanced return certificate.
Track every product of optional prefix layers, including identity from
the empty choice. To append a cycle σ, reject if σ⁻¹ is in the bitset;
otherwise union the bitset with its left translate by σ. This catches
exactly the first occurrence of a nonempty identity product.

Enumerate length-seven words up to simultaneous label renaming and
time reversal with each cycle inverted. Both preserve return feasibility.
Keep only the lex-minimum relabeling of each prefix, since a smaller
relabeling of a prefix also makes the full word smaller. Apply the
reverse+inverse check at full length only. There are **49,229**
canonical product-free words.

Independently enumerate all nonempty actual return masks for each word
by following or skipping the one outgoing switch at each layer from
each possible initial label. Try each nonempty whole-layer arc union
and solve exact cover by those masks. For any uncovered arc, try every
actual return that uses it and lies entirely inside the uncovered set.
All 49,229 words have a unit cover. The verifier checks actual return
membership, disjointness and complete layer usage. Longer words would
contain a seven-layer prefix. The lexicographic transposition construction
gives six layers and the exact integer distance replay checks them.

The gap from product-one is strict. The chronological word

    (01), (023), (12), (013), (23), (021), (13), (023)

has no nonempty identity product. Delete layers 5 and 8. The retained
14 switch arcs, ordered by layer and then by position in each written
cycle, are exactly covered by the return masks 70, 1544, 2080, 4097,
8336 and 16640, with bit zero the first switch. The replay verifies
both assertions. No floating point or LP solver is used.

Run `python unit_returns_k4.py` in this directory. This is not
end-to-end Lean. Next: try to bound general k with balanced returns.
Even a polynomial serial bound still needs a separate coupling across
different chain orders to settle the source question.
