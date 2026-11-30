# Centered angular cells sharpen the finite binomial KL bounds

Use the notation of [draft #211](https://github.com/derekblair/math-proofs/pull/211). Let a=1−x, with 0≤x<1, and let C₋<0.5725 and C₂<1.0858 be the current certified variational bounds for the one-sided and two-sided angular kernels. A centered mesh improves the additive constant in both finite inequalities to 2+sqrt(pi)/3. The one-sided and two-sided target bounds are respectively 1/sqrt(a) and 2/sqrt(a)−1, with x=t/n as in Agrawal. This yields the one-sided inequality in [Agrawal's conjecture](https://arxiv.org/abs/1904.02291) for x≥36/37. A separate treatment of the two endpoint masses yields the two-sided inequality for x≥13/15. These are paper improvements with exact arithmetic controls and use the draft's variational certificates. No new Lean or priority claim.

## The centered mesh

For each interior k set q=k/n and use the cell I_k=[q−1/(2n),q+1/(2n)] in probability coordinates. These cells are disjoint up to endpoints. The density f(u)=(u(1−u))^(−1/2) is convex, since log f is convex. Its integral over a centered interval is at least interval length times its midpoint value. Thus the existing self-mode inequality gives

    c_n(k) ≤ f(q)/sqrt(2 pi n) ≤ sqrt(n/(2 pi)) ∫_(I_k) f(u) du.

Write θ(u)=arcsin sqrt(u). Each point of the angular cell differs from θ(q) by at most c_n/√n, where

    c_n = √n (arcsin(1/√n) − arcsin(1/√(2n)))
        = ∫_(1/√2)^1 (1−v²/n)^(−1/2) dv.

For the first bound, any half-cell in u is an interval of length 1/(2n) lying between 1/(2n) and 1−1/(2n). The integral of the convex angular derivative over a translate of this fixed-length interval is convex in its starting point. Symmetry makes its maximum equal at the two extremes. At the left extreme the angular difference is the one in the formula. The substitution v=√(nu) after using the arcsine derivative proves the second formula. The integral decreases with n, so c_n≤c_2=π√2/12.

Apply the same shift-to-mode argument as the [prior Poisson comparison](https://github.com/derekblair/math-proofs/blob/1d0c35c119a0c9c80b59e861bc0de67d3b92bcbb/research/reports/binomial-poisson-sharp-prefactor/README.md), but now with scaled shift c_n √a. For a full unimodal kernel, the shift adds a plateau of width 2c_n √a in the scaled integral. For the one-sided lower kernel it adds at most the same width. Multiplying by √(2/π) gives normalized discretization error h_n√a, where

    h_n = 2√(2/π)c_n ≤ √π/3 < 0.591.

All upper integration domains may be enlarged to the full angular support plus the shift. The one-sided comparison is unchanged by reflection. This proves the claimed one-sided finite bound because at most one tilted endpoint and the untilted region each contribute at most one. In the two-sided case the same argument gives

    √a E exp(x n D) ≤ B(T,p) + √a(h_n + p^(T²) + (1−p)^(T²)),
    T=√(an).

The n=1 case can be handled separately: each one-sided moment is at most two, while the two-sided moment is at most 2^x by concavity in p, and 2^x≤1+x≤2/√(1−x)−1. Degenerate p gives moment one.

For the one-sided cutoff, if a≤1/37 then C₋+(2+√π/3)√a<1. Since 0.5725=229/400 and 0.591=591/1000, the exact check is (2591/1000)^2<37(171/400)^2.

## Two-sided cutoff x≥13/15

Take a≤2/15 and hence √a<0.3652. The required inequality after normalizing is B(T,p)+√a(h_n+1+p^(T²)+(1−p)^(T²))≤2.

If T≥1, then the endpoint sum is at most one and n≥8. The integral for c_n is bounded by (1−1/√2)√(8/7), by bounding the integrand at v=1. Therefore h_n < 2·0.799·0.293·1.07 < 0.502. The draft's interval-certified C₂ gives the exact rational upper bound 1.0858+2.502·0.3652<2.

If 0≤T≤1 the endpoint sum is at most 2^(1−T²) by concavity, and that is at most 2−T² by the secant bound for 2^y on [0,1]. The [angular divergence inequality](https://github.com/derekblair/math-proofs/blob/6bfc0eaca5e40ae5066633f0258021fd27fc50f0/research/reports/binomial-angular-kl-half-power/README.md) bounds B by the integral of a centered Gaussian over an interval of length π/2. Among translates of that interval the centered one is largest, since the Gaussian is symmetric and decreases from its center. Now integrate exp(−z)≤1−z+z²/2 on that centered interval. It gives

    B(T,p) ≤ √(π/2) T [1−π²T²/48+π⁴T⁴/2560]
           ≤ 1.254 T [1−0.205 T²+0.039 T⁴] = U(T).

The rational-coefficient polynomial U increases on [0,1], since its derivative divided by 1.254 is 1−0.615T²+0.195T⁴≥0.385. The endpoint bound decreases. Divide [0,1] into 200 equal rational subintervals [l,r]. Each box uses the rational upper bound U(r)+0.3652(1.591+2−l²), strictly less than 2 in all 200 cases. The [exact replay](replay.py) certifies these cases and the displayed large-T and one-sided inequalities with BigInt cross-products. The elementary estimates use 3.14<pi<22/7, and the replay also checks every rounding inequality used for the quartic and angular-error constants. The largest certified small-T upper bound is exactly 199571207/100000000 in the last box. The result sharpens draft #211's written intervals without changing its limiting variational constants. Full parameter ranges remain open.
