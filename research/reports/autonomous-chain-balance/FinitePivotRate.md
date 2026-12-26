# Sharp order of finite-size convergence for minimal-pivot strong odds

Let ρ_n be the infimum of C00 C11/(C01 C10) over n-element posets with minimal pivot a and two incomparable singleton probes x,y (in the nonzero off-diagonal case). The preceding rank-tilted theorem gives ρ_n≥4/3 and a family showing convergence to 4/3. Here is a quantitative improvement:

$$
\rho_n\ \ge\ \frac43+\frac{4}{\sqrt{27n}}-\frac{2}{9n}\qquad(n\ge3).
$$

In fact ρ_n−4/3=Θ(n^{-1/2}); the following argument bounds its asymptotic normalized excess by

$$
\sqrt{32/27}\le
\liminf_{n\to\infty}\sqrt n(\rho_n-4/3)
\le
\limsup_{n\to\infty}\sqrt n(\rho_n-4/3)
\le\frac{8}{3\sqrt3}.
$$

We do not identify the exact asymptotic constant for actual posets. This is a strengthening of strong XYZ for minimal pivots, not the global balance constant in the 1/3–2/3 conjecture.

## Reduction to a uniform initial rank interval

Condition on both probes after a. This is the uniform extension of an augmented poset in which a is still minimal. Its rank-count sequence is nonincreasing: move a one step earlier in a linear extension; the adjacent predecessor cannot be comparable to a and the swap is injective. Thus the conditional number of predecessors-in-the-extension K has a distribution which is a mixture of uniforms on {0,...,r−1}, with 1≤r≤n−2 (the two probes are later). Explicitly, if p_k are the nonincreasing rank probabilities, the mixture weight of a prefix of length r is r(p_{r-1}−p_r), with zero beyond the support.

The rank-dependent odds estimate in RankTiltedOdds.md for two singleton groups is

$$
\operatorname{OR}\ge
\frac{\mathbb E[(K+1)(K+2)/((n-K-1)(n-K-2))]}
{\mathbb E[(K+1)/(n-K-1)]^2}.
$$

For a uniform prefix write X=K+1, uniform on {1,...,r}, and

$$
A_1(r)=\mathbb E\frac{X}{n-X},\quad
A_2(r)=\mathbb E\frac{X(X+1)}{(n-X)(n-X-1)},\quad
R_r=A_2(r)/A_1(r)^2.
$$

The bound on mixtures is at least min_r R_r: each A₂(r)≥(min R)A₁(r)² and E[A₁(r)²]≥(E A₁(r))². Thus no classification of the conditional rank histogram beyond monotonicity is needed.

## Explicit uniform-prefix bound

Let g(X)=1/(n−X). We have A₁=E[Xg] and A₂≥E[X(X+1)g²]. Write ν for the law tilted by X, ν' for the law tilted by X(X+1), and ν_g for ν further tilted by g. Then by one-variable Jensen,

$$
R_r \ge \frac{\mathbb E X(X+1)}{(\mathbb E X)^2}
\left(\frac{\mathbb E_{\nu'}g}{\mathbb E_\nu g}\right)^2.
$$

The first factor is 4(r+2)/(3(r+1)). For the second,

$$
\frac{\mathbb E_{\nu'}g}{\mathbb E_\nu g}
=\frac{1+\mathbb E_{\nu_g}X}{1+\mathbb E_\nu X}.
$$

Compare the g tilt to g₀(X)=1+X/n. The likelihood ratio g/g₀=n/(n²−X²) is increasing, so Chebyshev's inequality under the g₀-tilted law gives E_{ν_g}X≥E_{ν_{g₀}}X. Writing μ=EνX, the latter equals μ+Varν(X)/(n+μ). The finite sums of the first three powers imply μ=(2r+1)/3 and Varν(X)=(r−1)(r+2)/18. In particular Varν(X)/(μ+1)=(r−1)/12 exactly.

Thus

$$
R_r \ge
\frac{4(r+2)}{3(r+1)}
\left(1+\frac{r-1}{12(n+(2r+1)/3)}\right)^2.
$$

Since μ<n, the right side is at least

$$
\frac43+\frac{4}{3(r+1)}+\frac{r-1}{9n}.
$$

Put s=r+1; AM–GM gives 4/(3s)+s/(9n)≥4/√(27n). This proves the explicit bound for every prefix and hence for every poset under the theorem's hypotheses.

## Exact rate and the two asymptotic constants

For r of order √n, uniform expansion of the two rational summands in powers of X/n gives

$$
R_r=\frac43+\frac{4}{3r}+\frac{2r}{9n}+o(n^{-1/2}).
$$

For completeness, write A₁=(EX)/n times [1+EX²/(n EX)+O(r²/n²)]. Likewise A₂ is E[X(X+1)]/n² times [1+E[X(X+1)(2X+1)]/(n E[X(X+1)])+O(r²/n²)]. The difference between the first-order relative numerator correction and twice the denominator correction is (r/6+O(1))/n, by the power sums. Expanding the first factor 4(r+2)/(3(r+1)) proves the display uniformly for r/√n in a fixed compact positive interval.

The minimizing prefix length must be of order √n: taking r≈√(6n) gives O(n^{-1/2}) excess, and the preceding explicit two-term lower bound forces both r=Ω(√n) and r=O(√n) for any minimizing r. Minimizing the displayed first-order correction yields the prefix-relaxation infimum 4/3+√(32/27)/√n+o(n^{-1/2}). This supplies the claimed asymptotic lower bound on actual posets.

For the upper bound, take the original sharp family: a is below the k-th element of an m-chain and has no predecessors; two singleton probes are independent of every other point. Thus n=m+3. Its exact cells, summing j=0,...,k−1, are

$$
C_{00}=\sum_j(m-j+1)(m-j+2),\qquad
C_{01}=C_{10}=\sum_j(j+1)(m-j+1),\qquad
C_{11}=\sum_j(j+1)(j+2).
$$

For k=Θ(√m), the exact polynomial sums give

$$
\operatorname{OR}=\frac43+\frac{4}{3k}+\frac{4k}{9m}+o(m^{-1/2}).
$$

For example C₀₀=km²[1−k/m+O(1/m+k²/m²)], C₀₁=(mk²/2)[1+1/k−2k/(3m)+O(1/m)], and C₁₁=(k³/3)[1+3/k+O(1/k²)]. Taking k≈√(3m) gives the upper constant 8/(3√3). Together these prove the sharp order Θ(n^{-1/2}); the gap between the normalized lower and upper constants remains.

## Verification and limitations

FinitePivotRateArithmetic.lean checks the first three finite power sums, the arithmetic AM–GM inequality, and the exact square reduction, on arbitrary natural parameters. All five facts report only propext/Quot.sound; no sorry or native computation. The graph/poset reduction, inequalities of real quantities and asymptotic argument are written mathematics and not an end-to-end Lean theorem.

finite-anchor-rate-replay.cjs checks all 15,931 uniform-prefix pairs (n,r) for 3≤n≤180 against each of the exact rational bounds, and exact chain witnesses through m=100,000,000. Their scaled excess converges numerically to 1.5396..., as predicted for that family. The numerical limits are not used as proof. The exact coefficient of the optimal actual poset family is left open.

Prior primary background reviewed includes [the classical strong XYZ proof](https://trotter.math.gatech.edu/papers/117.pdf) and [Chan–Pak's survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf). Their centered-anchor finite-n sharp result is different from the minimal-pivot rate here and is already credited. Indexed searches did not establish priority; actual Google search remained unavailable.
