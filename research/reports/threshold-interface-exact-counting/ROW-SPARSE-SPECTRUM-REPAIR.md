# Batched right-prefix repair for row-specific score spectra

Split n=a+b Boolean variables into x,y. Work on the ordinary cube or a specified Hamming slice |x|+|y|=t. Let S(x,y) be any explicit signed sum of m threshold outputs. A constant score term can be a constant gate. For each feasible left row x, supply a list D_x of at most d distinct candidate score values. Let E be the total number of feasible pairs for which S(x,y) is not in D_x. An exact count for any efficiently evaluable acceptance predicate on the score takes
```text
 poly(input,d) · ((m+1)(n+1))^O(d) · (2^a + 2^b + E).
```
The score lists may be entirely different across rows. No restriction on bottom weight rank is needed. Polynomial-bit rational data and candidate lists give polynomial-bit arithmetic overhead per record; one can also use the exact arithmetic real model for the moment and multiplicity identities.

## Moment batches with active rows only

For fixed right prefix p, compute the moments M_j(x,p)=Σ_y S(x,y)^j for all queried x and j≤2d, summing only over feasible right completions of p. Expand each power as a multilinear polynomial in Boolean bottom outputs. At most (m+1)^(2d) distinct monomials occur, with degree at most 2d. For one monomial the corresponding gate intersection is a dominance count on projected right scores, queried by the chosen left assignments. Weighted quota is exact: partition right points and left queries by the complementary Hamming weights, taking account of the fixed prefix. Strict/weak gate ties are handled by ordering events as appropriate for each orthogonal dominance coordinate. Standard dimension-doubling range counting or median recursion gives (right records + queries)·poly(input)·(n+1)^O(d) for each monomial. Coefficients of the moment combination may vary by row since they are applied to the already recovered counts.

Compute the nonnegative energy Σ_y P_x(S(x,y))² from these moments, where P_x(z)=∏_{w∈D_x}(z−w), and an empty product is one. It is positive exactly when that row-prefix has a genuine exception. From the root keep only positive row-prefix pairs, querying both children in grouped batches. At depth ℓ, the right completions for all distinct prefixes queried are disjoint and total at most 2^b, regardless of how many left rows are in each batch. Including zero test children, after the root there are at most 2E queried row-prefix pairs per depth. The root uses at most 2^a. Thus exact exception listing costs at most the claimed bound, including literal checks at positive leaves. In particular an entire row does not fall back to brute enumeration simply because it has one rare score outside its supplied list.

Preserve the root moments. Subtract each exception's contribution to recover moments on the listed scores. Their counts follow from Lagrange interpolation: the polynomial L_w(z)=∏_{v∈D_x,v≠w}(z−v)/(w−v) is one at w and zero at all other candidates. Sum its moments. It yields exact nonnegative integer multiplicity even for a candidate absent in that row. Add the exception labels directly.

The same batching finds one unlisted score per row in poly(input)·((m+1)(n+1))^O(d)·(2^a+2^b) time: keep only one positive right prefix per active row, test one child, and select a positive one. Repeating discovers the entire score set when it has size at most d. For strict sparsity with outliers, arbitrary witness choice alone need not recover the dominant list.

## Recovering candidates by exact-verified sampling

There is a Las Vegas variant when the candidate lists are unknown. In each feasible row, every core value occurs on at least an α fraction of the feasible right assignments, all outlier scores together occupy at most α/4 fraction, and core size and aggregate exceptions are bounded by supplied d and E₀. Take O(n/α) independent uniform feasible right samples per row and keep values observed on at least an α/2 fraction of samples. An exponential tail bound and union over at most 2^n distinct row/value pairs yields a constant probability that every row gets its correct core set. All accepted answers are exact even if that sample heuristic proposed a different useful set: discard lists exceeding the size bound, and run the exact repair with a work budget implied by E₀, aborting and retrying if exceeded. A successful sample ensures the budget holds. Adds poly(input)·2^a/α sampling cost, with no approximate correctness.

## Strictly beyond all-or-nothing fallback

On the middle slice n=2a let L(x)=4Σ2^j x_j and S=L(x)+y₀+2[y=¬x]. The equality indicator is the sum of [Z≥C] and [Z≤C] minus one, with Z=Σ3^j(x_j+y_j), C=Σ3^j. Base three makes the equality exact, so the example uses only O(n) bottom gates. The indicated exception is always feasible on the slice. For D_x={L(x),L(x)+1}, there is exactly one exception per row, while almost every row actually has three distinct raw scores, and the candidate spectrum may vary across exponentially many rows. Thus the new size-two certificate handles these rows without the previous full-row fallback. This is an algorithmic guarantee separation, not a lower bound for the example itself.

## Verification

The BigInt replay compares row moments against literal scores and checks reconstruction, per-depth record bounds, and one-new-witness selection. It includes 68 exact fixtures, 3,052 admitted points, 3,650 row-prefix queries, 411 exceptions and 238 independent witnesses. It uses literal orthant counts for finite verification; the asymptotic dominance routine is the written proof. Prior [row moments](ROW-SCORE-MOMENTS.md) establishes the all-or-nothing baseline and links to primary sources. No unrestricted threshold-SAT result, full Lean formalization or priority claim.
