# Rank certificates for every six-letter Latin-square predicate

For the structure tensor of **any** order-six Latin square, complex rank is at most **12**. The exact rank and exact border rank are certified in **seven** of the 22 isotopy classes. This gives exact dense coordinatewise search, with arbitrary input sets and even a different order-six Latin square per coordinate, in soft-O(n+12^d) bit operations and working bits. At d≤log₆ n+O(1) this is soft-O(n^1.38686), compared with soft-O(n+18^d) from the generic paired-permutation decomposition. The bound is for this density regime, not for every multiplicative constant in d=O(log n), and does not establish that 12 is necessary in any class.

## Upper certificate: two-row cycle trades with additive cost

Let rows i,j have symbols s_t,t_t on the columns c_t of a length-ℓ cycle of their relative permutation. Swapping the two rows only on those columns preserves the Latin property: the set of symbols replaced in each row is the same, and each column just exchanges two cells. The multiplication tensor changes by

```
(a_i−a_j) × Σ_t b_(c_t) (e_(t_t)−e_(s_t)).
```

The output differences in the sum add to zero, so, by choosing the last as the dependent vector, this is a sum of at most ℓ−1 rank-one products. This works along any pair of slices of any of the three factors, by temporarily permuting axes and undoing the permutation. Relabeling rows, columns and symbols leaves the rank unchanged.

Seed the cyclic class with rank 6 via its six Fourier products. Seed the S₃ group table class with rank at most 9: its group-algebra multiplication splits as two scalar products and a 2×2 matrix product (the two one-dimensional representations and the usual two-dimensional representation), and the latter uses seven products by Strassen. Both seeds and the cycle corrections can be taken over Q(ζ₆); for S₃ the two-dimensional representation on the zero-sum part of the permutation representation is rational.

Enumerate the 9,408 reduced squares and take the lexicographically first representative of each isotopy class, matching [the known census](https://users.cecs.anu.edu.au/~bdm/data/latin.html). Build a finite graph of cycle trades: at a representative temporarily permute axes, exchange along any one cycle of a pair of rows, then undo the axis permutation and reduce the result. The edge has weight ℓ−1 and joins the corresponding precise isotopy classes. The check runs shortest paths from the two seeds with starting costs 6 and 9. Each reached cost is a rank upper bound by explicit concatenation of decompositions; shortest-path optimality is used only within this graph, not asserted for arbitrary rank decompositions. The largest certified cost is 12.

## Lower certificate: projected tangency matrices

Use the [order-five tangency argument](../coordwise-l5-rank-eight/RANK.md), retaining four of the six slices of the first mode. The proof of the bound 2r(r−1) on the matrix rank for complex border rank r applies unchanged, since the two-dimensional common annihilator lives in the four-dimensional first mode. Here the matrix is 144×144. Test all fifteen coordinate-slice projections; use the largest pivot count modulo 101, and recheck that projection modulo 103. The pivot count gives a lower bound over C. Ordinary flattening also gives at least 6, as the first-mode slices have disjoint nonempty support.

The seven sharp class indices (0-based, sorted lexicographically as in the replay) are 0,1,2,14,16,17,18, with ranks 6,7,8,9,8,9,8 respectively. This is a partial classification, including only bounds in the other classes. The upper bound comes from explicit exact decompositions, not border degenerations.

## Witness search and verification

Apply the local bilinear maps axis by axis to each dense input, take the pointwise product of the resulting arrays, then contract back to the six-letter output alphabet. If the per-coordinate certified costs are r₁,…,r_d, the maximum array size is their product, at most 12^d; each linear contraction has fixed local width. Finite-field arithmetic is not required for this algorithm: exact degree-two cyclotomic arithmetic, scaling by common denominators to the dth power, has O(d+log n) bit length because the table family is fixed. The resulting counts give decisions for the requested labels. Halve the first list to recover one witness at logarithmic overhead; the Latin property determines the second label from the first and output. The tensor-power method is the same as for the [five-letter transform](../coordwise-l5-rank-eight/PROOF.md).

Run `python verify.py` with NumPy for the 22 rank intervals, enumerated trade graph and 330 projected certificates. The elimination is integer modular arithmetic with no floating point; all intermediates are bounded by 103²+103. This is a computer-assisted rank certificate, not Lean verification, a timing benchmark, or a full classification of order-six tensor rank.
