# Limit of a universal signed-rectangle preprocessing route for exact K5

This is a representation theorem, not a K5 time or circuit lower bound. It directly tests whether the one-factor structure in #277 can be made universal by allowing arbitrary signed coefficients, overlapping rectangles, free support outside individual rectangles and an arbitrary sparse exception matrix.

Let F be any fixed field with 0≠1, n≥16, N=n², L=ceil(log₂(2n)), v=floor(N/(64L)), q=floor(N/64). For an arbitrary n×n Boolean matrix A consider representations
```
A = Σ_R u_R v_R^T + E
```
over F, with total list size Σ_R (|supp u_R|+|supp v_R|)≤v and E supported on at most q ordered entries. Neither rectangle products nor their cancellations are required to be inside A's structural support. Rectangles may overlap arbitrarily and coefficient magnitudes/bit sizes are unrestricted. Only correction **support** is charged; correction values are arbitrary and possibly unbounded. At most 2^(N/2) of the 2^N Boolean matrices have such a representation. The same bound holds if one only requires the **zero/nonzero pattern** of the representation to agree with A, an even weaker condition. Thus a uniform random Boolean factor with probability at least 1−2^(−N/2) needs Ω(n²/log n) actual membership occurrences even allowing q arbitrary changed entries. For exact Boolean values the obstacle also applies over any fixed nonzero commutative ring, by reducing through any maximal-ideal quotient to a field; zero-pattern-only language in this paragraph stays over fields, since reduction may kill nonzeros.

## Exact field-agnostic counting proof

Remove any empty-sided rectangle. There are at most v nonempty rectangles and at most v membership records. To encode a support skeleton, label its rectangles with numbers ≤v, and write a sequence of length w≤v, one entry per listed coordinate, in an alphabet of size 2nv (side plus vertex label plus rectangle label). Use a canonical order of records per skeleton, or overcount all encodings. If v=0 there is one empty skeleton. If v≥1 there are at most (v+1)(2nv)^v skeletons. Within a fixed skeleton of w variables, one coefficient represents each listed vector entry (we may allow even zero values at a listed position). Each summed-base matrix entry is a polynomial p_i of degree at most two in those variables. No signs or order on F are used.

Fix the correction set Q, |Q|≤q. On entries outside Q, look at supports S realized by those fixed polynomials. Choose one parameter witness x_S per realized support. To every realized support assign the product polynomial Π_{i∈S}p_i, of degree at most 2N. Its evaluation at x_T is nonzero exactly when S⊆T: this is where we use that the coefficients are in a field. In increasing-cardinality order the evaluation matrix is upper triangular with nonzero diagonal (among equal-size unequal supports the entries are zero). Thus these product polynomials are linearly independent, and the dimension bound on polynomials of total degree at most 2N in w variables gives at most binom(w+2N,w)≤binom(v+2N,v) attainable supports. Exact Boolean patterns are a subset of supports; alternatively for them the polynomial Π_{i∈S}p_i Π_{i∉S}(1−p_i) on entries outside Q evaluates an identity matrix directly, again with degree at most 2N. This is a direct use of [Rónyai–Babai–Ganapathy, JAMS 2001](https://doi.org/10.1090/S0894-0347-01-00367-8), the primary polynomial zero-pattern argument; no priority claim for that method.

Inside Q, the corrected output pattern has at most 2^|Q| possibilities regardless of how E values depend on the rest of the representation. Thus for one field the full factor probability is bounded by the count
```
(v+1)(2nv)^v · binom(2N+v,v) · Σ_{j≤q} binom(N,j) 2^j
```
(where the skeleton factor is 1 at v=0). For v≥1 use binom(2N+v,v)≤(3N)^v, and (2nv)(3N)≤(2n)^5. Those powered factors consume at most 5v log₂(2n)≤5N/64 bits. The sum over j is at most (q+1)2^(9N/64), since binom(N,j)≤(eN/j)^j for j≥1, j log₂(eN/j) increases on (0,N], e<4, and q≤N/64. Include j=0 without exception; it contributes one. Finally (v+1)(q+1)≤(N+1)^2, with 2log₂(N+1)≤N/4 for N≥256 (check at 256 and differentiate). Total logarithm at most 30N/64<N/2. The same upper bound holds at v=0 by omitting the unused term. The argument counts arbitrary adaptive choices of skeleton, exception set, coefficient magnitudes, prior decomposition masks, and ordered label permutations; combining multiple rank-one pieces uses their combined actual occurrences. Hard examples are for each fixed field separately, not a claim that one randomly selected matrix is simultaneously hard for every possible field without further argument.

For #277-style use, complete all nine other role pairs on domains of size n, so sparse input edge parameter m=Θ(n²), even for arbitrary designated Boolean support. A polylog-membership rectangle family would have at most O(n polylog n) occurrences, far below v. An arbitrary exception allowance m^μ for any fixed μ<1 eventually lies below q. Thus the promised alternative that preserves old 1.8076 through μ=.746 and stays subquadratic through μ=.998 cannot become a universal unconstrained algorithm just by finding such decompositions. This statement permits even arbitrary cancellations and larger cover support than the proof needs. It applies to single designated-factor literal compression; rearranging several input factors jointly or computing only the scalar without forming/encoding the factor is outside the representation obstruction.

## Separate deterministic result if per-rectangle magnitudes are charged

For n a power of two, let H be the Sylvester ±1 Hadamard matrix H(i,j)=(−1)^popcount(i&j), and A=(J+H)/2. Work here over real or complex scalars. For any exception set Q of k pairs (values still unlimited), let H' be H with those k entries set to zero. Since HH^T=nI, the operator norm satisfies ||H'||≤√n+√k by the Frobenius norm of the discarded k entries. The inner product <H',A> is the number of positive H entries outside Q, at least (n²+n)/2−k since ΣH=n. Every rank-one term x y^T supported on one rectangle obeys
```
|<H',x y^T>| ≤ (√n+√k) ||x||₂ ||y||₂
               ≤ (√n+√k) M_R (|supp x|+|supp y|)/2,
M_R = max_{i,j}|x_i y_j|.
```
The first inequality also holds for complex x,y using the standard conjugated form of the operator-norm estimate. The second follows from max-coordinate times square-root support bounds and AM–GM. E drops out exactly without any magnitude assumption on E. Consequently
```
Σ_R M_R (|supp x_R|+|supp y_R|) ≥ (n²+n−2k)/(√n+√k).
```
In particular if all rank-one term entry magnitudes are ≤polylog n and k≤n^(2−δ) with fixed δ>0, the list mass is Ω(n^(1+min(δ,1)/2)/polylog n). At k=0 and bounded amplitudes the explicit lower bound has exponent 1.5. This deterministic strengthening does not say that the unweighted list mass must be large when individual rectangle magnitudes are unbounded; for that arbitrary-field statement rely on the separate counting result above.

## Verification and limits

Native Node control checks exact binomial bounds on eight parameter choices; enumerates coefficient realizations of small overlapping rectangle skeletons over F₂ and F₃; verifies both the zero-pattern triangular independence witness and the Boolean identity witness; checks Sylvester orthogonality, total positive count, and masked Frobenius terms on six sizes. The asymptotic proof is independent of these finite controls.

The current matched positive #277 conditional arithmetic exponent is not disputed; this result only separates its input promise from generic dense-factor supports. The preceding unrestricted exact comparator remains the separately audited internal #260 2.001109+ε. The standard clique grouping framework in [Dalirrooyfard–Mathialagan–Vassilevska Williams–Xu Example 3.4](https://arxiv.org/html/2307.15871v2) is stated for detection. [Amanov–van den Berg–Zuiddam](https://arxiv.org/html/2610.30054v1) supplies the rectangular W upper used in the positive engines; this representation obstruction needs no matrix multiplication assumption or lower result. [Williams–Zamir §6](https://arxiv.org/html/2611.09764v1#S6) is not a published exact signed sparse K5 comparator. No unconditional count lower bound, breakthrough, or practical timing claim.
