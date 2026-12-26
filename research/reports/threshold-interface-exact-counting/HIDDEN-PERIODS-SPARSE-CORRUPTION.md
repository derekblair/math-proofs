# Discover a periodic score hidden by sparse corruption

Let S be a signed linear-threshold score on n Boolean variables. Assume that an unknown exact score R differs from S at at most K points, where K≥1 is supplied. The period space P of R has unknown codimension d. Set ℓ=ceil(log₂(2K+1)). Under the conditions
```text
 (d+1)ℓ ≤ n,   n−ℓ−d ≥ ℓ,   ℓ ≤ n/3,
```
there is a deterministic algorithm recovering P, a quotient table of R, and the full exception set in poly(input) times
```text
 2^(n/2) sqrt(K+1) + (K+1)2^d.
```
It needs no supplied directions or actual corruption count. Exact threshold counts follow by correcting the baseline count at every exception. The promise is not asserted to be decidable in this same runtime.

## A capped exact period verifier

For each v, report points with S(x)≠S(x⊕v) by the prefix square-energy oracle in ADAPTIVE-AND-NEAR-XOR-PERIODS.md, stopping after 2K+1. At each depth the visited nodes are bounded by both the full number of prefixes and O(K+1): completed positive branches charge reported leaves, and only one partially explored root-to-leaf path remains. Summing geometric levels gives poly(input)·2^(n/2)√(K+1).

If v∈P, observed discrepancies start only in the corruption set or its translate, so there are at most 2K. If v∉P, quotient translation is an involution that disagrees in both directions on at least one pair of P-cosets. At least 2|P|−2K of the resulting starting locations still disagree in S, which exceeds 2K because |P|≥2^(2ℓ)>2K. Thus the capped oracle exactly tests membership in the unknown P under the promise. Among 2K+1 reported discrepancies at least one avoids both corrupted endpoints, producing a genuine baseline witness once we have an exact R evaluator.

## Bootstrap ℓ true periods

Try quotient-dimension guesses g=0,1,… until a valid seed is found. For a guess take g+1 disjoint consecutive blocks of ℓ coordinates (reject guesses that cannot fit). For each block consider its complementary coordinate subspace V, and test any 2K+1 distinct affine translates. Run the adaptive exact period algorithm on each restriction of S, capped at rank g. Require a strict majority of original tested cosets to return the same canonical local subgroup, with at least ℓ independent basis vectors. Certify those ℓ vectors globally using the capped verifier. A candidate failing global checks is discarded.

When g=d, one block is good: otherwise there would be for each of d+1 disjoint blocks a nonzero dual vector in P^⊥ supported inside that block, contradicting independence. For the good block P+V fills the cube. Its every clean translate sees the full quotient of R, so the restriction has exact period subgroup P∩V, of dimension n−ℓ−d≥ℓ. At most K of the tested translates have corruption, giving the required strict majority. Every earlier accepted candidate is also safe by global verification. The seed span Q has 2^ℓ≥2K+1 distinct shifts. Over all polynomially many guesses and blocks up to success, the local cost of O(K+1) checked slices per block, each of cost poly(input)·(2^((n−ℓ)/2)+2^g), fits the claimed bound.

## Exact baseline, full quotient and flood fill

For every x, evaluate S(x⊕u) at any fixed 2K+1 distinct u∈Q. At most K are corrupt and all others equal R(x). Majority by exact value gives R. Now run the original adaptive algorithm on R with this evaluator. For a rejected candidate make at most 2K+1 pairs of baseline calls before a genuine witness must appear (one listed mismatch avoids both corrupted endpoints). The extra K² calls per failed verifier, a polynomial number of times, fit 2^(n/2)√(K+1) since ℓ≤n/3. This returns all of P and a quotient representative table, including its scores, at the stated cost.

For each supplied seed basis direction in Q, list all observed disagreement edges. Keep only their exceptional endpoints by comparing with R via the quotient table. In each Q-coset the clean set is nonempty, because |Q|>K. The basis graph is connected, so every connected component of exceptional vertices meets a disagreement edge to a clean vertex, where constancy of R forces unequal S scores. Flood along basis directions through exceptional vertices from all seeds. This lists every exception in poly(n)K additional work, including any interior exception with no directly differing neighbor. Each exception contributes the difference of its actual and baseline threshold indicators. All arithmetic exact, with polynomial bit overhead for rational inputs.

## Replays and scope

Two BigInt replays check exact bootstrap and recovery. First: 131 fixtures, 305 candidate blocks, 1,303 restricted cases, 213 corrupt points with two interior cases, and 393 threshold counts. Independent: 61 fixtures, 180 tested blocks, 462 clean and 146 contaminated restrictions, 79 repairs including one interior corruption. Their internal oracles are literal; the written complexity proof uses the already-documented dominance and adaptive Walsh backends. Neither proves unrestricted THR∘THR SAT, P vs NP, or a priority claim. Full theorem not formalized in Lean.
