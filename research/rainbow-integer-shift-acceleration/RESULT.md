# Exact integer rainbow 2-factor counts below the direct ternary bound

**Theorem.** Given a properly edge-colored simple graph on n vertices with n named colors, each a matching, the exact number of its spanning undirected 2-factors using every color once can be computed deterministically in
\[
3^{\,n-\Omega(\sqrt n)}\operatorname{poly}(n)
\]
bit operations and polynomial working space. This includes deleting any vertex of any one-factorization of K_(n+1), then restricting edges arbitrarily. The saving is superpolynomial relative to the directly derived 3^n coefficient sieve, not a smaller constant exponential base. No claim is made about fastest known published methods, priority, deterministic detection best bounds, listing, the combinatorial existence conjecture, or Lean verification.

The ingredient specific to the graph model is a concentration bound on all matching-color evaluations simultaneously. In contrast to the separate modular shift packet, replacing proper color classes by arbitrary quadratic forms is not justified for this integer time bound.

## Exact coefficient, signed weights, and arbitrary shifts

Write F_c(x)=sum_{uv in color c} x_u x_v. The coefficient of x_1²⋯x_n² in the product of the n forms counts every undirected factor once by its unique color selections. For any integer constants a_c, the same coefficient in P_a=prod_c(F_c−a_c) is unchanged because only its total-degree-2n part matters.

The scaled functional L(f)=f(−1)−2f(0)+f(1) kills degrees 0 and 1 and gives 2 at degree 2. On polynomials of total degree at most 2d in d variables, the tensor functional gives 2^d times the squared-product coefficient: any surviving monomial has exponent at least two in each coordinate. Using every variable, rather than fixing one to 1 as in an unshifted homogeneous root-of-unity filter, is essential. The finite replay contains a genuine restricted circular K6 counterexample to fixing an extra variable to one after shifting.

Use b low variables and h=n−b high variables. At high assignment x in {−1,0,1}^h denote by C_c(x) the sum of x_u x_v over allowed high-high edges in color c. If more than 2b constants satisfy C_c(x)=a_c, the specialized low polynomial is divisible by terms of total degree greater than 2b and its desired low coefficient is zero. In all cases this prune is exact.

For a live high point, stream the low grid and substitute t ξ_i for low variable i. Multiply the resulting univariate color factors, each C+Lt+Qt², modulo t^(2b+1). Extract t^(2b) and sum using weights (1,−2,1) tensorized over low variables. This extracts 2^b times the desired low coefficient in O*(3^b) time. The high polynomial after the true low coefficient has total degree at most 2h, so the high weighted sum scales the remaining coefficient by 2^h. Finally divide the integer numerator exactly by 2^n. No per-point division, floating arithmetic, exponential low DP workspace, or existence inference is used.

## Ternary high assignments and matching-color concentration

Let the high values \(\xi_i\) be independent uniform ternary signs in {−1,0,1}. Define
\[
S=\sum_c C_c(\xi)^2=D+Z,\qquad
D=\sum_{\{u,v\}\text{ high allowed}}\xi_u^2\xi_v^2\le n(n-1)/2.
\]
The remaining homogeneous fourth-order term is
\[
Z=2\sum_c\sum_{\{e,f\}\subseteq E_c^\mathrm{high}}\ \prod_{v\in e\cup f}\xi_v.
\]
Each of its edge pairs consists of four distinct vertices, since each color is a matching. For any four-set U there are only three unordered perfect-match pairings, each counted at most once because each allowed edge has one color. Thus its coefficient is 2 m_U, with 0≤m_U≤3, and \(\sum_U m_U\le n\binom{\lfloor n/2\rfloor}{2}\). For independent Rademachers \(\epsilon\), orthogonality gives
\[
\|Z(\epsilon)\|_2^2=4\sum_U m_U^2\le12n\binom{\lfloor n/2\rfloor}{2}\le (3/2)n^3 .
\]
There is an elementary weaker saving: all coefficients are nonnegative, so expanding any even moment lets one compare the ternary moment termwise to the Rademacher one (both odd moments vanish, and even ternary moments are at most 1). Standard degree-4 Bonami hypercontractivity then gives norm at most a constant times \(p^2 n^{3/2}\). With a shift radius \(n^{5/8}\) that would already give \(3^{\,n-\Omega(n^{3/8})}\). The following sharper tensor estimate gives the claimed square-root exponent.

Let \(A_{ijkl}\) be one if the four indices are distinct and edges ij and kl are both present with the same color, zero otherwise. Then
\[
4Z=\sum_{ijkl}A_{ijkl}\xi_i\xi_j\xi_k\xi_l
\]
because each unordered pair contributes eight ordered tuples. Any three fixed indices have at most one possible remaining index: one known edge fixes its color and the matching property determines at most one neighbor for the third vertex. Thus the Hilbert–Schmidt norm is at most \(n^{3/2}\). For every 1|3 flattening the max row sum is ≤n² and max column sum ≤1. For every 2|2 flattening each max row and column sum is ≤n, since after choosing a third index the last is forced at most once. The induced ℓ2 norm is at most the square root of the product of max row and column sums (Cauchy–Schwarz), so every bipartition norm is at most n. Every finer partition norm is also at most n: merge its blocks into two nonempty groups and tensor the old unit vectors inside each larger block; the two tensor products still have norm at most one.

For even p, compare the ternary moment of the ordered chaos termwise to the Gaussian moment with the same coefficients. This is valid because coefficients are all nonnegative, all odd moments vanish, and every nonzero even ternary moment is at most the corresponding standard Gaussian moment. To decouple without a symmetry assumption, partition the vertices iid into four labeled groups and retain only terms with the coordinate-i vertex in group i. Each nonzero term survives with probability 4^−4, so the original Gaussian polynomial is 4^4 times the average of the restricted polynomials. On every fixed partition the retained Gaussian groups are independent; restricting coordinates cannot increase any partition norm (pad test vectors by zeros). Apply [Latała, Theorem 1](https://doi.org/10.1214/009117906000000421) for decoupled Gaussian chaoses, whose p-norm bound is a constant times the sum of \(p^{|\pi|/2}\|A\|_\pi\) over all partitions of the four coordinates. Minkowski over the random partitions gives, for even p≥2,
\[
\|Z\|_p\le C\left(\sqrt p\, n^{3/2}+p^2 n\right).
\]
Taking an even p of order ε√n for sufficiently small constant ε makes the right side at most \(n^2/2\) for all sufficiently large n. Markov then bounds \(\Pr[Z\ge n^2]\) by \(\exp(-\Omega(\sqrt n))\). The proof needs no explicit Latała constant for the algorithm.

## Deterministic range-limited shifts

Take \(M=\lceil2\sqrt n\rceil\), \(Q=2M+1\le7\sqrt n\), and \(b=\lfloor\sqrt n/100\rfloor\). A high grid point is good if at least n/2 colors are eligible, meaning \(|C_c(x)|\le M\). A bad point would have \(S>2n^2\) and hence \(Z>n^2\). Therefore the fraction of bad grid points is at most \(\exp(-\Omega(\sqrt n))\).

If shifts are independently uniform integers in [−M,M], a point with m eligible colors has exactly a Bin(m,1/Q) count of matched constants: only eligible colors can hit and each does independently with probability 1/Q. At a good point the mean is at least \(\sqrt n/14\), and \(2b\le\sqrt n/50\) is less than half that mean. By the multiplicative binomial Chernoff bound the probability a good point remains live is \(\exp(-\Omega(\sqrt n))\). Including bad points gives expected total live count \(3^h\exp(-\Omega(\sqrt n))\).

To derandomize, minimize exact conditional expectation over successive shifts. At a high point, after proposing the next shift, let r be the number of future shifts, m the number of eligible among those r, and k the additional matches allowed by the 2b threshold after the proposed choice. Its numerator contribution is
\[
Q^{r-m}\sum_{j\le k}\binom mj(Q-1)^{m-j}
\]
with common denominator \(Q^r\). The sum is zero when k<0 and \(Q^m\) when k≥m. The tail numerator and multiplier can be tabulated in polynomial space. Test each next shift by streaming high points, sum exact integer numerators, and select a minimum. Every step’s average equals the previous conditional expectation, so the final live count is at most the starting mean. Recomputing constants and eligibilities, scoring all Q choices at every stage, and scanning dead points cost polynomial times \(3^h\).

The surviving low work is \(3^b\operatorname{poly}(n)\) per point. Since \(b=\Theta(\sqrt n)\) asymptotically, the setup and the live work satisfy the theorem. All scoring numerators are bounded by \(3^h Q^n\); coefficients and accumulated signed interpolation numerators have absolute value at most \(6^n(n+M)^n\), from the l1 norms of color forms and interpolation weights. These are \(O(n\log n)\)-bit integers. Even schoolbook integer arithmetic is adequate for the polynomial factors. The high grid is streamed, the low series has \(2b+1\) entries, and no proof-only tensor or moment computation is performed by the algorithm.

## Limitation of the constant-shift prune and replay

In a full one-factorization, for b=o(n), each color has Ω(n) allowed high-high edges even after deleting the fixed root. Its C_c is a sum of m independent products of two uniform ternary signs, with characteristic function \(5/9+(4/9)\cos t\). By Fourier inversion, \(0<5/9+(4/9)\cos t\le\exp(-c t^2)\) for \(t\in[-\pi,\pi]\) and an absolute c>0; integrate its m-th power to get a maximum point mass O(m^−1/2). Thus for any fixed shifts the expected number of hits is O(√n), and when \(b/\sqrt n\to\infty\) (while b=o(n)) Markov implies \(1-o(1)\) high points remain live. This is a limitation of that prune, not a lower bound for other integer algorithms.

Run python3 replay.py. It verifies ordered tensor sparsity, all flattening degree bounds, actual fourth-order decompositions, exact ternary/Rademacher second moments and moment comparisons on finite factorization controls, and literal conditional scores with ineligible colors. It computes integer counts by the streaming evaluator and two independent direct enumerations for all restrictions of circular K4 and K6 after deletion, with extra full K8/K10 and varied roots, deletions and split controls. No tests are treated as proof of asymptotic estimates.

The direct ternary extraction has classical Waring and differential precedents in [Pratt](https://arxiv.org/abs/1807.06194) and [Brand–Pratt](https://arxiv.org/abs/2005.05143). [Björklund–Husfeldt–Lyckberg](https://doi.org/10.1016/j.ipl.2017.04.015) gives prior finite-field and prime-power vanishing methods for ordinary permanents. [Current primary work on ordinary permanent, hafnian and Hamilton-cycle counting](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.138) obtains subexponential-factor savings in those settings, but we checked no reduction transferring those bounds to the globally rainbow undirected count here. The ingredient above is the integer concentration bound for matching-color quadratic forms. This is a construction with checked finite controls, not a priority claim.
