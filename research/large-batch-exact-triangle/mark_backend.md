# The long-middle exponent for once-marked weighted triangle aggregation

Input: simple undirected graph with n vertices, m edges and exact rational weights, and an arbitrary supplied set T of t marked edges. Let M be the number of graph edges incident to an endpoint of T. Output: sum of products of triangle weights, including each triangle with at least one marked edge exactly once. We use the arithmetic-operation model over Q (not an integer-bit-complexity claim). A triangle-free unmarked graph is permitted but not required.

**Theorem.** Fix any real beta >= 1 and suppose M = Theta(t^beta). Let
    d(beta) = ((12 beta+6) - sqrt((12 beta+6)^2 - 52(4 beta+1)))/26.
Then the output is computable in O(n+m+t^(beta+d(beta)+epsilon)) time for every epsilon > 0, in the arithmetic-operation model plus adjacency bookkeeping. The conclusion uses the rectangular upper bound in Uznański, *Rectangular matrix multiplication from polynomial products*, arXiv:2610.10494v2, over characteristic zero, and does not require its matching lower bound or any positive-characteristic extension.

At beta=1, d=5/13; for every fixed beta>1, d<5/13, strictly improving the previous full-input marked-cover bound O(n+m+M t^(5/13+epsilon)) even when its square backend gets exponent 9/4. For example at beta=2 the exponent on t drops from 2.384615 to 2.354439 (one can remove the input-scan domination by allowing m=Theta(M)). This is a comparison against the previous square-batched method, not a claim of priority or unrestricted triangle improvement. For beta=1 the all-marked input includes triangle counting.

## Proof

Degrees d_T are taken in T. Choose thresholds D=Q=ceil(t^d); H consists of vertices with d_T>D. Use sorted neighbors and exact edge membership in logarithmic overhead, or suitable dictionaries. First discard graph edges disjoint from endpoints of T; no triangle using a marked edge needs any discarded edge. Keep all t original marked edges.

1. Define C={e in T: at least one endpoint outside H}. For each e in C, scan the graph neighbors of one chosen endpoint of e outside H. Enumerate triangle completions and accumulate their weight only when e is the lexicographically least C-edge in the triangle. Each low chosen endpoint's neighbors are scanned at most D times, and their degree sum is at most 2M. Cost O(MD) up to logs.
2. By subtracting trace cubes, compute the difference between all triangle weights on H and all-unmarked triangle weights on H. A symmetric weighted adjacency has trace(A^3)=6 times the sum because no loops are allowed. Cost O(|H|^(9/4+epsilon)) plus linear read.
3. A remaining triangle contains exactly two H vertices (the ends of its marked edge), its third vertex is an apex outside H, and both apex-incident edges are unmarked (otherwise step 1 applies). For each apex, collect its unmarked neighbors in H, of size k_v. The sum of k_v is at most M. For k_v<=Q list neighbor pairs; multiply those on marked edges with their weights. The scan is O(MQ) up to logs. For larger k_v, there are b<=M/Q apex rows in a matrix X, whose columns correspond to H and whose entries are the unmarked edge weights or zero. Compute X^T X as ONE rectangular product; for each marked edge within H multiply its matrix entry by the marked edge weight and add it. No unmarked or duplicate triangles contribute.

Pad both outer product dimensions to h0=O(t^(1-d)), and the middle to b0=O(t^(beta-d)); choose the same hidden constant to ensure b0>=h0. Put x=1-d, z=beta-d. The rectangular arithmetic exponent is at most x+z+x^2/(4z), since z/x>=1. Input/output densification is covered: x+z and 2x are no greater than this exponent. The rectangular exponent also dominates (9/4)x since z/x>=1 and k+1+1/(4k) is increasing for k>=1. The deterministic runtime exponent beyond n+m is thus max(beta+d, beta+1-2d+(1-d)^2/(4(beta-d))). Its two numerators meet at d specified in the theorem. Equivalently, d solves
    3d = 1 + (1-d)^2/(4(beta-d)).
At d=1/3, left minus right is negative. At d=5/13 it is zero for beta=1 and strictly positive for beta>1. On the interval in between, (1-d)^2/(beta-d) decreases strictly, because its derivative is (1-d)(1+d-2beta)/(beta-d)^2 < 0. Hence the solution is unique and the strict improvement is a polynomial factor t^(5/13-d), with arbitrarily small exponent slack. Dyadic thresholds give the same exponents.

## Deliberate comparisons and limitations

- Bader et al., *Cover Edge-Based Novel Triangle Counting*, DOI 10.3390/a18110685, works with cover-edge sets and intersection-based counts. We do not claim cover-edge sets, signed trace expansion, or high/low partitioning as new.
- Alon–Yuster–Zwick sparse triangle count handles the fully marked case. At beta>1 its generic bound with 9/4 square multiplication is M^(18/13+epsilon) once irrelevant edges are discarded; the claimed formula improves this stated generic bound too.
- Alman–Vassilevska Williams, *Refuting the 3SUM and APSP Conjectures via Lopsided Sparse Triangles*, arXiv:2610.06783, uses sparse queried entries on matrices with an especially short middle dimension, and returns those entries, not only a scalar. Here the high-apex Gram is long-middle, b0>=h0; we make no claim to beat their short-middle theorem.
- The runtime is a corollary of recent rectangular multiplication research, not a new rectangular matrix multiplication algorithm. The characteristic-zero arithmetic formulation avoids treating asymptotic field-operation claims as bit bounds. The exact reference uses blocking, not a practical implementation of Uznański's multiplication. No Lean verification is claimed.

## Reproduce exact reference

Run python3 marked_rect.py. It compares an exact structural implementation using integer Strassen blocks to literal triple enumeration on 6,561 exhaustive signed-mask threshold combinations and 2,500 seeded random signed-mask threshold combinations, plus a forced 5 by 69 by 5 long-middle case. The repeated backend calls validate exact logic, not the new exponent.
