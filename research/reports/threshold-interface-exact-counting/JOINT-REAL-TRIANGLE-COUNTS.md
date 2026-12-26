# Bit-independent real dominance-triangle counting in fixed dimension

For every fixed r≥1, consider r real edge weightings on the same complete tripartite graph with N vertices in each part. For every edge ij in the asked part, count the third vertices k satisfying
```text
 A_h(i,k) + B_h(k,j) <_h C_h(i,j)     for h=1,…,r.
```
where each relation is strict or weak. There is an exact Las Vegas algorithm in expected time O(N^{3−δ_r}) for some fixed δ_r>0 independent of real magnitudes. The real operations are comparisons, sums and differences; the thin matrix arithmetic is on 0/1 inputs with integer outputs, in the source model. The algorithm also counts any fixed Boolean connective on these conditions by summing over accepted truth patterns (negating a condition changes strictness); equality can be two weak tests. Balancing three groups of n Boolean variables gives exact fixed-r quadratic PTF circuit counting in O*(2^{(1−δ_r/3)n}) for arbitrary real coefficients, with no weight encoding/bit dependence in this model. Padding shorter outer parts can be omitted from outputs; short inner blocks use actual size and zero matrix padding, or pad the number of inner coordinates to a multiple of the block length with an always-failing dummy. This is not an unrestricted TC0 result.

## Block and scalar pivots

Let d=ceil(N^a) with a>0 small and process blocks of d inner indices (last possibly shorter). Put L=ceil(N^b) for rank buckets and λ=a+rb. For each h and requested (i,j), find within the current block the greatest attained sum p≤C_h(i,j), or record absence. Use the per-block procedure in the proof of [Alman–Vassilevska Williams, Lemma 36(a)](https://arxiv.org/html/2610.06783v1): polylog scalar pivot-count batches and O~(N²) further time. A pair with an absent predecessor has zero count. Otherwise choose any index attaining the predecessor. A weak query becomes ≤p; a strict query becomes <p if p=C_h(i,j), and ≤p otherwise. Thus each retained pair is assigned an r-tuple of pivot indices and strictness flags, at most (2d)^r classes. For a fixed coordinate h, pivot u, and inner index k, compare the row value A_h(i,k)−A_h(i,u) with the column value B_h(u,j)−B_h(k,j) using the flag. This is Fredman's difference identity, valid for strict and weak comparisons.

For each (h,u,k,flag), sort the 2N labeled occurrences of these real values, breaking equalities by putting columns first for a strict comparison and rows first for a weak one. The order within one side may be arbitrary. Cut the sorted list into L buckets of consecutive positions of width ceil(2N/L), allowing empty trailing buckets. The true comparison for different buckets is exactly whether the row bucket is lower. Each same-bucket set of row-column pairs has size O(N²/L+N) in total over buckets for this fixed (h,u,k,flag).

## Fast far count and cheap fringe

For each nonempty pivot-vector class, take two 0/1 matrices with inner dimension D=O(d L^r) padded to Θ(d L^r), indexed by (k, b_1,...,b_r). Row i has ones only at the actual vector of its buckets for each k. For each j and k the column indicator is one iff all b_h are strictly less than its corresponding column buckets. The dot product is exactly the number of k accepted with different buckets in all coordinates. Mark only the pairs belonging to the class for querying. Across all classes at most N² entries are queried per block. The matrices are generated explicitly in O_r(ND) per class. Sorting all scalar lists takes O~_r(Nd²) per block. No real weights appear as matrix entries.

For the remaining triples, enumerate same-bucket pairs only once per SINGLE (h,u,k,flag), not a pivot vector. For each enumerated pair inspect the stored vector for (i,j) and require it has this pivot and flag in coordinate h; skip rejected or unasked pairs. Check whether h is the first same-bucket coordinate under the stored vector and then evaluate all r real tests literally. Thus each accepted remaining triple is counted once. Cost per block is O_r(d²(N²/L+N)); a failed test in another coordinate can simply be detected here. No fragment can overlap the far count.

The scalar predecessor search applies this exact same count construction for r=1 within the same d,L and with its arbitrary common subset of active k. Its pivot groups have total N² requested pairs and at most 2d classes. It may pad its matrix dimension to Θ(d L^r) used in the joint pass. Hence the same upper bounds dominate its work, times only polylog factors per block, and it is called before joint processing. There is no circular use of the joint oracle.

## Quantitative parameter check

[Alman–Vassilevska Williams, Corollary 31](https://arxiv.org/html/2610.06783v1) allows constants c>10 and 0<θ<.9 with q=(H(θ)+θ log 9)/log 4, γ=θ log((c−1)/9)/log 4, D≤N^ε for ε<R_c(γ). It preprocesses N×D and D×N polynomially bounded integer matrices in O(N² log²D / D^γ) and answers any entry in O(D^q logD). Take λ<ε<R_c(γ). Over all O(N/d) blocks, the exponents, omitting polylog factors, are:
- preprocessing: 3+(r−1)a−γλ;
- queries: 3−a+qλ;
- explicit setup: 2+(r−1)a+λ;
- sorting: 2+a;
- fringe: max(3+a−b,2+a);
- all extra pivot work: 3−a, plus scalar counting already dominated by the above.

Take b=2a, so λ=(2r+1)a. First choose fixed θ sufficiently small so q<1/(2r+1). Then choose fixed c sufficiently large so γ>(r−1)/(2r+1). The radius R_c(γ) is strictly positive. Finally choose a>0 so λ<R_c(γ), (r−1)a+λ<1, and a<1/2. All exponents are strictly below 3. The constant δ_r can be any positive value below their minimum slack, and need not be useful numerically. No uniform in r bound for growing r is claimed. Example for r=2: c=8000, θ=.067, a=.00004, b=.000046, λ=.000132, γ>.3281, q<.2836 and R_c(γ)>.0001439. This gives δ_2=.0000025 after slack, which works for arbitrary reals in the stated model. Earlier bit-sensitive methods can have vastly better constants for bounded weights; this gives a distinct bit-independent regime.

Comparison to the independent signed equality obstruction: a proof that arbitrary sign conjunctions need large total coefficient mass in one equality-atom basis does not prevent this algorithm, which uses pair-specific rank pivots and counts residual triples directly. The reduction uses the published thin product and scalar predecessor machinery as black boxes. The attached Lean file checks only the integer predecessor and logical fringe identities, not real geometry, count complexity or the source theorems. The exact BigInt replay uses direct reference pivots and explicit sparse dot products; it tests the decomposition, not the fast black boxes. An independent check verified every exponent, the AVW call conditions and the tie handling. The reference replay checked 147 mixed strict/weak fixtures, 3,183 requested pairs, 15,364 literal triples, and 93,175 fringe candidates; the tie-owner counter matched all 2,788 reached fringe triples exactly. No claim of novelty or resolution of P versus NP.
