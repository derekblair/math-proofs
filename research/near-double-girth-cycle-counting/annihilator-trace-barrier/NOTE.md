# Exact high-girth trace is not determined by a compact annihilator

Let B be the dart nonbacktracking matrix of a bounded-degree, simple undirected graph. Even knowing the *true entire minimal polynomial* of B, the true girth and size, and the entire unordered degree sequence does not determine tr(B^h) for h=Θ(log n).

For an infinite family, start with a common connected bounded-degree logarithmic-girth LPS background X with true girth g, and append one disjoint union of cycles to each copy of X:

* A: C_g, C_g, C_g, C_(2g), C_(3g)
* B: C_g, C_(2g), C_(2g), C_(3g).

Both add 8g vertices of degree two and 8g edges. The two graphs have the same true girth g and are both non-vertex-transitive. Each C_a contributes two permutation cycles of length a in the dart graph. Its minimal polynomial is exactly x^a−1 over every field: fewer than a applications on one coordinate basis vector are linearly independent. A direct sum takes the least common multiple, and both collections contain all three lengths, so the combined minimal polynomial is identical even after adjoining the common background. Yet at h=3g a dart cycle of length a contributes 2a to trace iff a divides 3g. Thus the traces differ by 4g. This also works at odd multiples h=(2j+1)g and gives a true high-girth counterfamily for annihilator-only recovery. The actual adjacency lists are different, the graphs are disconnected, and richer projected Krylov data can distinguish them. No adjacency-list algorithmic lower bound follows.

Even stronger for a single projected probe: on a direct sum of permutation cycles with projection containing one coordinate per cycle, a scalar moment sequence encodes a weighted linear combination of periodic sequences, not their unknown multiplicities. Choosing the same probes supported on the common X produces literally identical scalar sequences at all orders on the paired construction. This is not a lower bound against generic random probes.

## What known algorithms do and do not buy

* [Wiedemann, IEEE TIT 1986](https://doi.org/10.1109/TIT.1986.1057137) uses O(n) black-box applications with sparse O(n) work per application in this model and randomized determinant preconditioning. A successful determinant calculation is exact over the chosen field; its routine cost is already quadratic. Calling it with matrix I−tB at O(h) scalar values does **not** recover just the first h coefficients, because the determinant can have degree n; computations must actually handle truncated series or recover full determinant data. Also a single scalar projection returning a recurrence is not the characteristic polynomial without multiplicity information, as the construction shows.
* [Eberly–Giesbrecht–Giorgi–Storjohann–Villard, ISSAC 2007](https://arxiv.org/abs/cs/0701188) improves dense inversion and related black-box outputs, not this scalar trace beyond n².
* [Peng–Vempala, SODA 2021](https://arxiv.org/abs/2007.10254) gives randomized approximate solution for well-conditioned systems with superquadratic bit exponent, not a subquadratic exact trace, while numerically rounding a trace estimate would require additive error less than half an integer.
* Exact [Ihara–Bass](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2023.27) reduces dart determinant dimension to original vertex dimension and places it in a sparse quadratic matrix polynomial, with log derivative extracting tr(B^h). This changes constant factors but does not by itself give a subquadratic coefficient algorithm. One useful restricted-promise Schur route is the separator packet; it does not extend to general expanders.

Confirmed baseline for unrestricted adjacency: sparse dart DP for each starting dart, O(n² h) arithmetic and O(n) live count entries; each count has O(h+log n) bits. The output is an integer of O(h+log n) bits, not n diagonals or a characteristic polynomial. For bounded degree and h=O(log n), exact modular representation/CRT can therefore be cheap compared to matvec costs, but random residues alone cannot remove multiplicity ambiguity. A single prime above n Δ^h gives ample count range; doing all arithmetic exactly over integers avoids questions of choosing it cheaply. No deterministic or randomized quadratic-exponent improvement established in the unrestricted model.

## Checks
Run python3 -I replay.py. It constructs two actual dart graphs for every g=3,…,20, verifies their dart permutation cycle types, checks equal minimal polynomial via exact polynomial LCM, and compares the trace against the literal dart propagation for each h≤4g. This finitely tests the adjoined components, not LPS construction or an asymptotic runtime.
