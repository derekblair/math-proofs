# Exact counting from hierarchical and displacement ranks of threshold scores

2026-12-03. Two deterministic, certified counting routes apply when the score matrix is **full rank and its entrywise reciprocal is also full rank**, even for dense bottom gates with arbitrary weights. They use exact batched Gram queries on explicit threshold circuits, not random score samples. One route learns a quadtree of low-rank blocks without a decomposition certificate. The other uses provided simple scalar labels and learns the rank of a displacement, while treating zero-label differences exactly. Neither rank promise is known to hold universally.

Fix a variable split and enumerate the half assignments; use N for the larger half-list size. Center the raw score at the cutoff, so acceptance is M(x,y)≥0 with equality included. Clear rationals to integer data, assuming polynomial bit length. The complete bipartite rectangle can be any explicitly enumerated sublists of the halves. A bottom test is [a_j(x)+b_j(y)≥0] and a constant can be included as an always-true gate.

## Learn a rank certificate in half-list time

The squared row norm of M, or the inner product of its row x with row p, expands into a weighted sum over pairs of bottom gates. For each ordered gate pair the batch uses points (b_j(y),b_k(y)) and queries (−a_j(x),−a_k(x)) on the diagonal, or queries (−a_j(x),−a_k(p)) for a fixed pivot row. Compute all 2D weighted dominance results by sorting the first coordinate and sweeping a compressed Fenwick tree on the second. Keep duplicates and comparison ties inclusive. A batch is poly(m,input bits)·O*(|X|+|Y|) with the usual logarithms suppressed. This is the same type of orthant accounting as the earlier [reciprocal learner](RECIPROCAL-RANK-LEARNING.md), used here for an output-sensitive hierarchy and for displacements.

Maintain a Gram-independent collection of pivot rows and their full Gram columns. Let K be the Gram matrix of pivots and g the vector against a candidate row. The determinant of the bordered Gram matrix equals det(K) times squared projection residual. Before the first pivot use the squared norm. A strictly positive determinant finds an independent row, and eventual all-zero residuals certify the full rectangle. The coefficient vector is K^−1g. Evaluate the pivot rows at all right assignments; scaled Cramer numerators and positive common det(K) give exact rational factors. If k+1 independent rows are found, return a certificate of rank failure at budget k without reading the rectangle. Pivot count, bit lengths, and exact rational arithmetic cost are polynomial in k and the input bit length (small determinants; no product across an exponential list). This takes poly(m,k,input bits)·O*(|X|+|Y|).

Count the weak sign from the factors. For rank at most two, use exact angular sorting of nonzero right vectors and count each closed halfcircle centered on a left vector with two binary searches. Compare half-plane and cross product over integers; isolate zero vectors and include perpendicular ties. This costs O*((|X|+|Y|)) including the rank-one and rank-zero cases. For larger fixed rank r, the elementary rational arrangement block method in the reciprocal report gives O*((|X|+|Y|)^(2−δ_r)) for a fixed δ_r>0, including lower-dimensional equality cells. Standard [partition trees](https://doi.org/10.1007/BF02293051) are another geometric backend. The replay below independently verifies the angular method and rank factorization; it does not implement the larger-dimensional arrangement machinery.

## Automatically refine a rectangle whose rank is high

Choose any fixed total order for each half list (it need not be the arithmetic assignment order). Start with the whole rectangle. At every node apply the rank-budget certificate. Count a certified rectangle directly. On a failure, halve each non-singleton list and recur on the child rectangles. A singleton side always has rank at most one. This is an exact algorithm even with no promises; entirely failed trees cost O*(N²) up to the input polynomial.

For a fixed threshold rank r, let the rank-failure tree have at most C·2^(ρj) failed nodes at depth j, with C≥1, 0≤ρ≤2. The successful nodes there are children of the previous failures, hence of the same order. A rectangle has side sizes O(N/2^j) until the last levels. Summing per-depth cost gives
```
O*( C·poly(m,input bits)·N^max(ρ,2−δ_r) ),
```
with δ_r=1 at rank 1 or 2 (absorbing a depth factor at equality). Thus any failure exponent ρ<2 gives a constant saving; no promised failure locations or certificates are required. In particular, in a hierarchical off-diagonal low-rank matrix, all sibling cross rectangles have rank ≤r, so only the two diagonal subproblems recurse at each rank failure. This is ρ≤1, giving deterministic half-assignment time for r≤2. Numerical [hierarchical block low-rank structure](https://arxiv.org/abs/1403.5337) is not new; the point here is exact sign counting, implicit access, certificate and an output-sensitive failure bound on depth-two circuits.

## Learn a displacement and handle all equal-label pairs

Given efficiently enumerable integer labels λ_x and μ_y, instead learn rank r of T(x,y)=(λ_x−μ_y)M(x,y). Direct evaluation of T at chosen pivots is easy. For its Gram batches expand the extra factors:
```
(λ_x−μ_y)(λ_p−μ_y) = λ_x λ_p − (λ_x+λ_p) μ_y + μ_y² .
```
Run weighted dominance for 1, μ_y, μ_y². The same proof certifies the entire displacement in half-list time and extracts exact factors, including its zeros.

Recursively bisect the sorted union of distinct labels, keeping each equality group together. In cross rectangles the sign of λ_x−μ_y is known, so count either T≥0 or T≤0. On a leaf of equal labels the displacement is identically zero and gives no information: count the original M, either literally or by the raw hierarchy method. At each depth the sum of the side counts of rectangles being split is O(N); the sum of certified geometric counting costs is O*(N^(2−δ_r)) by superadditivity of the power. Thus this is exact in O*(N^(2−δ_r)+R0) times the input polynomial, where R0 is the sum of the equality-block fallback costs (or simply Σ_λ |X_λ||Y_λ| if counted literally). For r≤2 and injective labels, R0=O(N), giving half-assignment time. A rank failure certificate does not indicate SAT hardness. A concrete SAT witness can be extracted by restricting variables one at a time and repeating positive-count tests, keeping the original decomposition and labels; restriction takes submatrices and never increases a certified rank.

## Separation from raw and reciprocal rank

For two half-string labels of equal length h≥1, let E_j=[x[1..j]=y[1..j]]. This is a difference of two LTFs on the integer difference of the two prefix values. Set c_j=2(−1)^(j−1) for j≤h and c_(h+1)=1. Then
```
M=c₁+Σ_{j=1}^h (c_(j+1)−c_j)E_j .
```
The diagonal is 1; any off-diagonal entry is the nonzero ±2 belonging to its first differing bit. Every sibling cross block is rank one. Yet M is the identity modulo two, so has full characteristic-zero rank; 2/M entrywise is J+I modulo two, where J is all ones. It is also nonsingular in F₂ since N=2^h is even and (J+I)^2=I. Thus the reciprocal has full rank as well.

For the displacement route use M=2u(x)u(y)−E_h, where u(x)=±1 depends on one bit. This uses the same two equality thresholds and two fixed Boolean conjunctions for unequal bits. Again the diagonal is 1 and other entries are ±2, so both ranks are full. With λ_x and μ_y the binary integer labels, the displacement kills the diagonal E_h and has rank at most two. Equality blocks are single cells. Both examples use polynomial-size THR∘THR. Unused coefficients can be made nonzero by adding a common small perturbation of magnitude less than 1/4 and moving each integer threshold to the preceding half-integer, without changing any gate output. This provides dense LTFs, although it does not claim equal-magnitude weights.

## Verification scope

Run `node check-hierarchical-displacement-counting.js`. It uses exact BigInt Fenwick sweeps, Gram Schur pivots, and angular counting. It independently checks 207,800 orthant queries as parts of 9,448 verified Gram entries, 6,332 factor entries, 108 hierarchy counts and 104 displacement counts, 756 ties, and eight simultaneous full-rank score/reciprocal examples. High-rank angle blocks in the replay use a separate literal count, not an optimized geometric implementation. The general proof is written, not end-to-end Lean-formalized; no unrestricted THR∘THR, CAPP, or novelty claim.

Live Google checked on 2026-12-03 for hierarchical low rank, threshold circuits and exact counting; the returned results include the nearby threshold-circuit algorithm/lower-bound and range-counting work, not a checked match for the particular two routes here. This is a search observation, not a priority claim. Foundational terminology references: [Aminfar–Ambikasaran–Darve on HODLR](https://arxiv.org/abs/1403.5337) and [Kailath–Kung–Morf on displacement rank](https://www.sciencedirect.com/science/article/pii/0022247X79901240).
