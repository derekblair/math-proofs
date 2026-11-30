# Uniform angular kernel in Lean and a smaller exact joint guard

`angularKernelIntegral_le` proves L(u) ≤ 29/50 for the original logarithmic kernel on **all u ≥ 0**. The compact Bernstein certificate covers u<5. For u≥5 the quartic minorant gives the half-Gaussian bound 1/sqrt(3) plus 2 exp(−75/8), below 29/50. Lean checks the analytic tail, the rational comparisons, and the change of variables t=1−v. It also checks the sixth-degree endpoint inequality in `angular_neg_log_cos_sextic`.

Replay with Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`:

```sh
bash VerifyAngularTail.sh kernel lake env lean --stdin
bash VerifyAngularTail.sh endpoint lake env lean --stdin
python replay-angular-joint-adaptive.py
```

The two stitched Lean inputs have SHA-256 `3e8a8092d61ca27a814c4bcd831caad8a2fa1922a05b83032c693a107cf5d7f8` and `590ab83b11905ada1effd98d7c3ca1762ae61a23dba38d6d2547624abc89e7be`. The kernel and sextic endpoint theorems use only standard axioms.

## Exact rational joint check

The external replay covers the same compact triangle 0≤r≤s≤3 as the previous joint proof. It uses **1,129** accepted rectangles instead of 11,682, plus four checked tail intervals and the constant tail estimate. It bisects only one axis at a time. Every accepted compact bound is at most 199999843/100000000 < 2. This is an interval cover, not pointwise sampling.

* On each box take n₀=max(2,ceil(6 T_lo²)), and use sqrt(a)≤min(sqrt(1/6),T_hi/sqrt(n₀)). This is sharper than using sqrt(1/6) for every box because a=T²/n.
* The centered error integral is bounded by four trapezoids on [1/sqrt(2),1]. The integrand (1−v²/n)^(-1/2) is convex: its second derivative is the sum of (1−v²/n)^(-3/2)/n and 3v²(1−v²/n)^(-5/2)/n². The replay also keeps the earlier uniform cap.
* The endpoint exponents are bounded by −r²−r⁴/(6T²)−2r⁶/(45T⁴) and the analogous expression in s. The earlier concavity bound is kept as an alternative.
* The local kernel integral uses eight even Taylor terms beyond the constant and the degree-12 polynomial minorant below, plus the global cap 29/50. For u in [l,r], use l² in the exponent and r in the prefactor.

For d≥4 define Q_d(t)=2t²−∑_{j=3}^{d−1} 4t^j/[j(j−1)(j−2)]−2t^d/[(d−1)(d−2)]. Put t=1−v. On 0<v≤1, E_d(v)=(H(v)−Q_d(1−v))/v has E_d(1)=E_d'(1)=0 and E_d''(v)=2(1−v)^(d−2)/v. For d=4 this follows from the quartic proof. The step Q_(d+1)−Q_d=2t^d(1−t)/[d(d−1)] subtracts 2t^(d−2) from E_d'', giving the stated derivative for d+1. Hence E_d≥0 and Q_d≤H, with the endpoint v=0 by continuity. These polynomial moments require no evaluation of logs.

The rectangle check and its local degree-12 and trapezoid comparisons are not yet kernel-checked. This does not close the large-tilt MGF theorem in Lean.
