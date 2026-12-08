# Exact marginal variation after deleting two minima

December 8, 2026. This note gives an error formula for a two-minimum reduction relevant to [Eriksson's Regime 3](https://airr.science/papers/ARR-2026-0PQH1RMQ6R8MGBR6/versions/v1/). This is neither a proof of the preprint's case taxonomy nor a lower bound for the full 1/3–2/3 conjecture. A targeted literature search did not locate the matching formula; no priority claim is made.

Let P have exactly two minimal elements u,c and let R=P−{u,c}. In a uniform R extension let U,W be the first ranks occupied by a successor of u,c respectively (R ranks start at 1, absent successors give |R|+1). Every R vertex lies above at least one of u,c, so min(U,W)=1, also when R is empty. The permissible insertion gaps for u have indices 0 through U−1 and analogously for c. Each pair of different indices fixes one order; a shared gap gives two orders. Consequently there are UW+min(U,W)=U+W preimages of each R extension, of which U put c before u.

Let H be P with the relations u<x added for each x in R. Thus the H extensions are exactly the P extensions starting u or c,u. Each R extension has W+1 H preimages: W choices with u first, plus the single c,u prefix. Let K=U−1, k=E K, w=E W, and T=1+w+k. The lost mass and full total variation are τ=k/T. After deleting the two minima, the respective densities of P and H with respect to the uniform R extension law are (U+W)/T and (1+W)/(1+w).

Their difference is [K−k(1+W)/(1+w)]/T. It is nonpositive on K=0 and K>0 forces W=1. The positive part therefore integrates to the exact projected total variation
[
ho = rac{mathbb{E}left[mathbf{1}_{K>0}(K-2k/(1+w))_+ight]}{T}.
]
 In particular, if q=Pr_P(c<u)=(1+k)/T≤1/3 then w≥2(1+k) and the threshold 2k/(1+w) is strictly below 1. Since K is an integer, the exact formula simplifies to
[
ho=	auleft(1-rac{2Pr_R(K>0)}{1+w}ight).
]
If τ>0 this is strictly smaller than the full variation. Each comparison involving only R vertices changes by at most ρ on replacing P by H. This is an additive comparison control and does not give the existence of a comparison with the balance margin required to settle Regime 3. It does not cover comparisons involving u or c.

## Replay

Run `node research/dossiers/two-minimum-marginal-tv/check.cjs` in the repo root. The author fixtures count all P extensions and the H subset literally, aggregate by their actual induced R orders, and compare the direct integer total-variation numerator to the formula. Expected: 600 cases, 284 with nonzero loss, 330 with q strictly below a third, all matching. These fixtures have two minima and a chain on c-only vertices, but are not a width-three census. No Lean proof or crossed execution is claimed.
