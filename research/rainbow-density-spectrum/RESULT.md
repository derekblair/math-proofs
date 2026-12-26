# Density-spectrum bounds for exact integer rainbow 2-factor counting

Given a properly edge-colored simple graph on n vertices with n named matching colors, the exact count of spanning undirected 2-factors using every color can be computed deterministically in polynomial space and
\[
O^*\!\left(3^n \exp[-\Omega(\Lambda)]\right)
\]
bit operations. Here \(\Lambda\) is the maximum of the following input parameters, with the second and third maximized over cohorts of colors formed by keeping all classes below a size threshold:

\[
\begin{split}
&\mu=\sum_c (2s_c+1)^{-1},\\
&\frac{\ell}{\max\{\sqrt d,(d\Delta)^{1/3}\}},\\
&\frac{\ell}{\max\{\sqrt d,(\ell\max(d,\Delta))^{1/4}\}} .
\end{split}
\]
For a given nonempty cohort, \(\ell\) is its number of colors, \(d\) the largest cohort class size, and \(\Delta\) the maximum vertex degree in the subgraph consisting of that cohort's edges. Empty colors give count zero; the vacuous n=0 instance has count one. Other colors are still included in the actual count. They need not obey the cohort's bounds. This is a new parameterized upper estimate relative to the previously derived integer shifts, not a priority or fastest-published claim and not a constant-base unrestricted result.

For example on n colors of class sizes \(\Theta(\sqrt n)\) and vertex degree \(O(\sqrt n)\), the read bound gives \(3^{n-\Omega(n^{2/3})}\operatorname{poly}(n)\). This exceeds the exponent saving in both the previous \(3^{n-\Omega(\sqrt n)}\) dense bound and the unequal-domain \(\mu=\Theta(\sqrt n)\) bound. The family discussed below has actual \(\Theta(n^{3/2})\) edges and at least \(\Omega(\sqrt n)\) admissible spanning factors. Edge-variable reductions to the recent [exact-one hitting set counting preprint](https://arxiv.org/abs/2611.00994) yield different guarantees; its \(2^{o(n)}\) sparse consequence requires \(O(n)\) edge variables and does not follow for this family by the explicit edge-variable reduction. No stronger same-model benchmark is asserted.

## Common exact computation, after proving eligibility concentration

We use the exact signed ternary sieve from the preceding integer shift packet. The desired count is the coefficient of \(\prod x_v^2\) in the product of the n homogeneous quadratic color polynomials. Subtracting arbitrary integer constants \(a_c\) cannot change the top-degree coefficient. Fix b low variables. For each high point \(\xi\in\{-1,0,1\}^{n-b}\), let \(C_c(\xi)\) be the low-specialized unshifted constant. More than 2b zero shifted constants prove the low coefficient zero. On an unpruned high point, substitute \(t\xi_i\) at each low grid point, compute the univariate \([t^{2b}]\) coefficient by polynomial-space truncation, and average with scaled weights (1,−2,1). This recovers the low coefficient times \(2^b\); the similarly scaled high sum yields \(2^n\) times the exact count. All working integers have \(O(n\log n)\) bits.

For either new mode, suppose a common integer radius \(M\ge1\) makes at least \(\ell/2\) cohort colors eligible (\(|C_c|\le M\)) at all but an \(\exp(-\Omega(\ell/M))\) fraction of high grid points. Select shifts independently uniform in [−M,M] only as an analysis. A good high point has mean matches at least \(\ell/(2(2M+1))\ge\ell/(6M)\) from the eligible cohort alone, so with \(b=\lfloor \ell/(100M)\rfloor\) the exact prune threshold is below half that mean. Independent lower-tail Chernoff gives live probability \(\exp(-\Omega(\ell/M))\), and adding bad points preserves the bound. All shifts are actually selected deterministically by conditional expectation streaming the high grid. The integer score for r future shifts, s eligible, and at most k allowable further hits is
\[
(2M+1)^{r-s}\sum_{j\le k}\binom sj(2M)^{s-j},
\]
using common denominator \((2M+1)^r\). Recomputing scores for every candidate costs polynomial times \(3^{n-b}\). The expected-bound live number times \(3^b\operatorname{poly}(n)\) is \(O^*(3^n e^{-\Omega(\ell/M)})\). If \(\ell/M\) is bounded, the same assertion follows even without pruning by changing the polynomial constant. The previously proved unequal-domain mode supplies the \(\mu\) term.

## Read-Delta channel

Choose integer \(M=\lceil 8\max(\sqrt d,(d\Delta)^{1/3})\rceil\) up to constant-factor rounding. For one cohort color, \(C_c\) is a sum of at most d independent centered variables in [−1,1], because its high-high edges are disjoint. Hoeffding gives
\[
\Pr[|C_c|>M]\le2\exp(-M^2/(2d)).
\]
The outlier indicators of the cohort form a read-\(\Delta\) family: each independent high vertex sign influences at most \(\Delta\) indicators, regardless of overlaps among colors. Let \(\bar p\) be their mean marginal. If it is zero there are no bad points. Otherwise [Gavinsky–Lovett–Saks–Srinivasan, Theorem 1.1](https://arxiv.org/abs/1205.1478) bounds probability of at least half being outliers by
\[
\exp[-(\ell/\Delta)D_{\rm KL}(1/2\|\bar p)] .
\]
Since \(M^2/d\ge64\), \(D_{\rm KL}(1/2\|\bar p)\ge\Omega(M^2/d)\) by expanding the binary divergence. As \(M^3\ge d\Delta\), this is \(\exp(-\Omega(\ell/M))\), as required. The implementation uses rounded integer roots to fix M, without assuming independence of different color sums.

## Fourth-chaos spectrum channel

Put \(B=\max(d,\Delta)\) and \(M=8\max(\lceil\sqrt d\rceil,\lceil(\ell B)^{1/4}\rceil)\). For the cohort's high-high edge sets write \(\sum_c C_c^2=D+Z\), where the diagonal \(D\le\ell d\). Each same-color pair of distinct edges contributes two copies of the product of the four endpoint signs to Z. Define \(A_{ijkl}=1\) for four distinct endpoint labels if edges ij and kl have the same cohort color, zero otherwise. Then \(4Z\) is its signed polynomial, with \(8\sum_c\binom{|E_c^H|}{2}\) nonzero ordered entries, hence \(\|A\|_{\rm HS}\le2\sqrt{\ell}\,d\).

For any 1|3 flattening the row count is at most \(2\Delta d\) (choose the fixed endpoint's incident edge and then the ordered second edge in that color); a fixed triple determines the fourth at most once, so the column count is at most one. For the aligned 2|2 each row and column has at most 2d entries. In either crossed 2|2, choose one neighbor of one fixed endpoint in at most \(\Delta\) ways, then the other neighbor is forced by the unique matching partner in that color. This holds on either side. Cauchy–Schwarz shows all bipartition operator norms are \(O(B)\), and merging blocks into two proves the same bound for every finer partition norm.

Compare even ternary moments termwise to Gaussian moments (all coefficients nonnegative, odd moments vanish). Partition the vertices uniformly into four labeled groups, and retain a term only if its i-th index lies in group i; its retention probability is \(4^{-4}\), so Minkowski costs only a constant factor and the retained model is decoupled. Coordinate restriction does not increase tensor partition norms. [Latała's decoupled Gaussian chaos moment bound](https://doi.org/10.1214/009117906000000421) then gives for even \(p\ge2\)
\[
\|Z\|_p\le C(\sqrt{p\ell}\,d+p^2 B).
\]
If at least half the colors are outside radius M, then \(\sum C_c^2>(\ell/2)M^2\), and subtracting \(D\le\ell d\) leaves \(Z>\ell M^2/4\). When \(\ell/M\) is large, take even \(p=\Theta(\ell/M)\) with sufficiently small constant. The first moment term is at most a small constant times \(\ell M^2\) because \(d\le M^2\); the second is likewise since \(M^4\ge\ell B\). Markov gives the needed \(\exp(-\Omega(\ell/M))\) bad fraction. For bounded \(\ell/M\) the desired theorem is trivial up to constants. The exact algorithm does not compute the tensor or sample Gaussians.

Both M scales and \(\mu\) are computable from the graph. Choose the mode and threshold maximizing its guaranteed saving parameter up to the stated integer-rounding constants. Taking the maximum does not allocate multiple exponential tables or enlarge workspace.

## Genuine inputs and exact tests

Over \(\mathbb F_{2^t}\) with n=2^t−1, properly one-factorize by differences and delete 0. Each primitive multiplicative ratio r yields the spanning rainbow cycle x→rx, with color (1+r)x. Choose d=\(\lfloor\sqrt n/2\rfloor\) primitive ratios distinct up to inversion; there are enough, since for odd n the product formula for Euler's totient gives \(\varphi(n)\ge\sqrt n\) (each prime power factor \(p^{a/2}(1-1/p)\ge1\) for odd p). Ratios distinct up to inversion yield edge-disjoint cycles. Allow exactly their union: each color has d edges and every vertex degree is 2d, while all d cycles remain legal factors. The implementation constructs finite fields at n=15,31,63 and checks those properties exactly.

Run python3 replay.py. The replay independently inventories tensors for actual finite cohorts, checking each flattening separately, verifies read depths and rational Finner moments with arbitrary small radii, checks root rounding, validates exact counts against literal selections, and tests the full portfolio. Finite tests are not claimed as proofs of the concentration bounds. No remote changes or Lean verification.
