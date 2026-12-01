# Exact rainbow degree-profile counting with a square-root exponent saving

Let G be a simple properly edge-colored graph on n vertices, consisting of m named matching colors, possibly with arbitrary edge restrictions. Fix k independent of n and positive prescribed demands \(1\le d_i\le k\) with \(2m=\sum_i d_i\). The task is to count exactly the edge sets selecting one edge of each color and realizing the prescribed vertex degrees. There is a deterministic, polynomial-space bit algorithm with time
\[
\left(\prod_i(d_i+1)\right)\exp(-\Omega_k(\sqrt n))\,\operatorname{poly}_k(n).
\]
For the k-regular case this is \((k+1)^{\,n-\Omega_k(\sqrt n)}\operatorname{poly}_k(n)\). The comparison is to the direct exact \(\prod_i(d_i+1)\)-grid coefficient sieve, not to a verified fastest special-purpose algorithm. No smaller constant base, priority, general rainbow-existence, or Lean claim is made. The ordinary k=2 case is separately documented and checked in the integer shift packet.

## Mixed-grid exact extraction

Associate a degree-two form \(F_c=\sum_{\{u,v\}\in E_c}x_ux_v\) to each color. The desired count is exactly \([\prod_i x_i^{d_i}]\prod_c F_c\). This uses exactly \(2m\) degrees, so replacing the factors by \(F_c-a_c\) for arbitrary integers cannot affect the count. Edges are unordered, and each allowed edge belongs to a unique color.

For demand d even, choose nodes \(-d/2,\ldots,d/2\). For demand d odd, choose \(\pm1,\ldots,\pm(d+1)/2\). Each grid has d+1 distinct integers symmetric around zero. For node s define the rational leading-coefficient Lagrange weight \(1/\prod_{t\ne s}(s-t)\); let \(S_d\) be the lcm of the absolute denominators. Using these weights scaled by \(S_d\) gives an integer functional that kills exponents below d and equals \(S_d\) on exponent d. On a polynomial of total degree at most the sum of demands, the tensor of these functionals therefore extracts precisely the prescribed monomial, scaled by the product of the denominators. Any surviving monomial has every individual degree at least its target, and the total cap forces equality.

Choose b low variables, let \(D_L\) be their total demand, and stream the heterogeneous high grid. If the number of zero constants in the low-specialized shifted factors exceeds \(D_L\), the low coefficient is zero. At every remaining high point, stream low nodes \(\xi\) while substituting \(x_i=t\xi_i\) for low variables. Each factor is quadratic in t; truncate at degree \(D_L\), extract that coefficient, and sum it with the low integer weights. This tensor sum is valid because the substituted coefficient is exactly the degree-\(D_L\) homogeneous layer, not an untruncated evaluation that could alias higher low degrees. The high polynomial after low extraction is degree at most the high demand sum, so use the high integer weights and finally divide exactly by \(\prod_i S_{d_i}\). All \(S_{d_i}\) and node magnitudes are bounded constants when k is fixed.

## Concentration and exact shifts

Set \(A=\lceil k/2\rceil\). Uniform independent high grid coordinates are symmetric, have mean zero, and are bounded by A, even though their grid sizes can differ. Write \(C_c\) for the unshifted high-high constant of color c. As previously audited for k=2,
\[
\sum_c C_c^2=D+Z,
\qquad
D\le A^4 n(n-1)/2,
\qquad
4Z=\sum_{i,j,k,l}T_{ijkl}x_ix_jx_kx_l,
\]
where \(T_{ijkl}=1\) if all four indices are distinct and edges ij and kl have the same color. Every three fixed indices determine at most one fourth, so the Hilbert–Schmidt norm is at most \(n^{3/2}\). The max row/column counts are at most \(n^2,1\) for 1|3 flattenings and \(n,n\) for 2|2; every bipartition norm is at most n, and a finer partition merges into a bipartition by multiplying unit vectors as tensors.

Even moments compare term by term to Gaussians scaled by A: all coefficients are nonnegative, each odd moment is zero, and each even moment is at most \(A^{2r}\), hence at most that of a scaled Gaussian. The same four-way random vertex partition restricts the multilinear chaos to disjoint Gaussian index sets with a constant factor \(4^4\), as each ordered term is retained with probability \(4^{-4}\). On each decoupled restriction [Latała, Theorem 1](https://doi.org/10.1214/009117906000000421) gives the moment bound \(O_k(\sqrt p\,n^{3/2}+p^2n)\) using those flattenings. Minkowski and Markov at even \(p=\Theta_k(\sqrt n)\) give \(\Pr[Z>A^4 n^2/2]\le\exp(-\Omega_k(\sqrt n))\).

Take \(M=2A^2\lceil\sqrt n\rceil\), \(Q=2M+1\le9A^2\sqrt n\), and \(b=\lfloor\sqrt n/(100kA^2)\rfloor\). If fewer than half the m colors have \(|C_c|\le M\), then more than \(m/2\ge n/4\) have \(|C_c|>M\), so \(\sum_c C_c^2>A^4 n^2\) and \(Z>A^4 n^2/2\). Thus all but an \(\exp(-\Omega_k(\sqrt n))\) fraction of high points have at least \(n/4\) eligible constants. If each shift is sampled independently and uniformly from [−M,M], at such a point the mean hits are at least \(\sqrt n/(36A^2)\). The threshold \(D_L\le kb\le\sqrt n/(100A^2)\) is less than half that mean. Binomial Chernoff then shows the expected live fraction is \(\exp(-\Omega_k(\sqrt n))\).

Derandomize by exact conditional expectation, choosing shifts in sequence. At a high point with r unrevealed shifts and s eligible among them, the integer numerator for allowing t further hits is \(Q^{r-s}\sum_{j\le t}\binom sj(Q-1)^{s-j}\), with common denominator \(Q^r\). Stream the high grid for each candidate, take the least total numerator, and repeat. The average over candidates equals the previous conditional score, so the final live count is at most the initial expectation. Score integers and interpolation numerators have \(O_k(n\log n)\) bits; all arrays are polynomial. For example each shifted color form after grid substitution has coefficient l1 norm \(O_k(n)\), each local interpolation weight is \(O_k(1)\), and the number of terms is at most \((k+1)^n\).

If \(B_H,B_L\) denote the products of high and low grid sizes, setup costs \(B_H\,\operatorname{poly}_k(n)\). Each live point costs \(B_L\,\operatorname{poly}_k(n)\), with no exponential table. Since each low demand is positive, \(B_L\ge2^b=\exp(\Omega_k(\sqrt n))\). Substituting the live bound gives the result. Zero-demand vertices, if present, can be deleted with their incident edges before starting; the exponent concerns the remaining positive-demand vertices.

## Exact controls

Run python3 replay.py. It independently checks the scaled Lagrange moment identities for degrees 1 through 12; compares the preshift integer count by two exact graph enumeration methods and the shifted low coefficient by a capped multivariate DP; covers actual k-regular cases with k=3,4,5 and mixed demands; and checks conditional numerators against complete shift completions where some constants lie outside the admissible shift interval. These controls are finite checks of the algorithm and arithmetic, not substitutes for the concentration proof.
