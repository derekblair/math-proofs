# Uniform exact joint real triangle counting for growing dimension

For arbitrary real weights, consider a fixed tripartition of N vertices per part, and r inequalities A_h(i,k)+B_h(k,j) <_h C_h(i,j) with strict or weak comparison in each coordinate. Count, for every (i,j), how many k satisfy a supplied Boolean circuit on their r truth values. For each fixed 0<epsilon<1 there is c_epsilon>0 so that the count is deterministic in
  N^3 / 2^Omega((log N)^(1-epsilon))
operations when r ≤ c_epsilon log log N / log log log N. Each real operation is a comparison, addition, or subtraction; other operations are on O(log N)-bit integer words under the model of the thin-product paper. The output counts are exact. Equivalently, splitting Boolean inputs into three balanced groups gives deterministic 2^(n-Omega(n^(1-epsilon))) exact model counting for O_epsilon(log n / log log n) arbitrary real quadratic predicates under any explicit Boolean top. Polynomial factors for evaluating an explicit polynomial-size Boolean top and forming edge tables are suppressed, not arbitrary overhead hiding the claimed saving. Degree-2 monomials miss a balanced variable part; more generally the same holds for any listed terms missing one of the three parts. No unrestricted TC0 or P versus NP claim.

This is not an application of fixed-constant Corollary 31 with varying constants. It uses the uniform cost and word size of [Alman–Vassilevska Williams, Theorem 30](https://arxiv.org/html/2610.06783v1), whose hidden constants depend only on the input weight exponent (matrices here are binary). The exact rank-bucket guts are in JOINT-REAL-TRIANGLE-COUNTS.md. Deterministic scalar predecessors use the polynomial tuple reduction in DETERMINISTIC-REAL-TRIANGLE-COUNTS.md, which in turn adapts [Chan, Itakura, Ma and Yu's rank-square search](https://arxiv.org/html/2610.42012v2). The underlying scalar results are not new claims.

## Uniform parameter certificate

All logarithms in this certificate are base 2. Put U=floor(log N), s=max(51,2r+1), ell=ceil(log(2s)), h=2048 s ell, C=2^(4h), m=floor(U/(100C)), and
  thin inner dimension D=4^m, recursion height L=Cm, box cutoff t=floor(m/h),
  inner block length d=2^u, u=floor(2m/s).
Use the following analysis when m≥2h and u≥1; otherwise use exact brute force. These conditions are eventually automatic in the stated range of r. In the joint pass use d² buckets per coordinate, so d^(2r+1) ≤ D. In the scalar predecessor's rank moments use d^6 buckets per coordinate, up to eight comparisons and up to d³ tuple-colors, so d^51 ≤ D. Pad both to exactly D with zeros. Individual short blocks use their actual inner length and zero padding, never count dummies.

In Theorem 30, let K=binomial(L,m), N0=3^(L−m), rho=9m/(L−m+1). Tile fit is automatic: sqrt(K) N0≤2^(L/2)3^L<2^(3L)≤N. As L≤U/100, the encoding term is at most N 10^L≤N^1.034, even without its denominator. We have rho≤9/(C−1)≤2^(−3h), 1/(1−rho)≤2, t≥m/(2h), hence rho^t≤2^(−1.5m). The total query combinatorial factor is
  sum_(j=0)^t binomial(m,j) 9^j
    ≤ (m+1) (9 e h)^(m/h)
    ≤ (m+1) 2^(m/(16s)).
The first inequality follows from binomial(m,j)≤(e m/j)^j and monotonicity of x log(9em/x) on 0<x≤m. For the second, 9e<32 gives log(9eh)≤16+log s+log ell≤128 ell. Thus precomputation per nonempty class takes at most poly(U)·N²·2^(−1.5m)+O(N^1.034), and queried entries cost poly(U)·2^(m/(16s)) each. Input values and indices fit the theorem's uniform O(log N) bits. The huge symbol C need not be generated for a failed parameter check: compare 4h against log U first.

## Summing all classes, blocks, and search rounds

A joint count has at most (2d)^r nonempty pivot/strictness classes. A deterministic scalar rank-moment batch (per predicate) has O(d³) classes for the bracket endpoints and tree interval. In both, total pairs queried per batch per block is O(N²), not multiplied by the number of classes. Let g=max(r,3); then (g−1)u≤m. Thus after processing at most 2N/d blocks, the box preprocessings sum (up to 2^r and polynomial factors in U) to at most
  N³ 2^((g−1)u−1.5m) ≤ N³ 2^(−m/2).
The encoding output work is at most N^2.034 2^m≤N^2.044, and explicit dense 0/1 matrix construction costs N² 2^(3m)≤N^2.03. The queries cost at most N³ 2^(−u+m/(16s)); since m≥s, u≥m/s, this is at most N³ 2^(−15u/16).

The joint fringe is enumerated by scalar groups and costs O(r d² (N²/d²+N)) per block, exactly as in the earlier draft (stop on the first tied coordinate). For rank moments the conservative per-group tuple enumeration costs O(d^6(N²/d^6+N)) per block. Sorting is at most the corresponding O(r N d² log N) and O(N d^6 log N), respectively. Hence together these cost at most poly(U)·(N³/d+N²d^5). The O(log²d) scalar predecessor batches, r coordinates, and ≤2^r accepted top vectors give at most an overall poly(U)·2^O(r) factor. For general Boolean top enumerate only truth patterns, negate a predicate by complementing its strict/weak relation and changing sign when needed. If an implementation has very large input top-circuit size, add its truth-pattern evaluation cost separately.

Taking c_epsilon small enough yields 4h≤(epsilon/2)log U for the claimed dimensional range and sufficiently large U, because s=O(r+1) and ell=O(log(r+2)). Thus C≤U^(epsilon/2), m=Omega(U^(1-epsilon/2)) and u=Omega(U^(1-epsilon)), dominating log U and r. The terms above give the asserted bound, uniformly in r, and at fixed r the same calculation gives an explicit positive exponent saving of order 1/(s·2^(4h)), i.e. 2^(-O(r log(r+2))). This fixed-r constant is only an existence bound, not an optimized exponent. The strongest integer-weight regime may instead use the earlier bit-based reduction; there is no claim of improving it. No novelty claim or full Lean proof is made.

## Structural checkpoint at logarithmic dimension

With r unrestricted up to c log N, even scores that are sums of three Boolean vertex labels include exact 3-Orthogonal-Vectors: for each coordinate make the strict test x_i[h]+y_j[h]+z_k[h]<3. The solution triples are identical, and the explicit matrices use at most O(N²r) setup. This is a parsimonious projection, not a hardship claim that assumes ETH or SETH. See [Dürr, Kipouridis, Lampis and Węgrzycki, ICALP 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.85/LIPIcs.ICALP.2026.85.html) for existing low-dimensional k-OV algorithms. A uniform positive saving for all logarithmic dimension constants would have to address that core instance, and applying the present slowly growing-dimension bound does not do so.
