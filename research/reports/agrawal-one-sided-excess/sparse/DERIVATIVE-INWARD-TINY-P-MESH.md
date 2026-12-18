# A short inward small-probability proof via the verified mesh transfer

**Status:** written analytic proof, not yet replayed in Lean. The transfer theorem and the weighted-kernel monotonicity used below already have Lean proofs in this draft. This is a simpler route to the high-intensity small-probability boundary, not a claim for the unrestricted sharp inequality.

Let `n > 0`, `0 < p ≤ 2⁻⁹⁶`, `np ≥ 512`, `a ≥ 0`, and `9/25 ≤ σ = an ≤ 288`. Write `F(z) = z exp(−z)` and let `R` denote the normalized derivative for the upper signed moment at probability `p`. Then

```
R < 603/1000 < 2/e.
```

## Rate lower bound

Write `K(r)=KL(r || p)`. For `r ≥ sqrt(p)`, the nonnegative contribution `−(1−r)log(1−p)` and `(1−r)log(1−r) ≥ −r` show that `K(r) ≥ r(log(r/p)−1)`. The latter elementary inequality for `(1−r)log(1−r)` follows by applying `log x ≤ x−1` to `x=1/(1−r)`, with the endpoint `r=1` direct. Also `log 2 ≥ 1/2` by applying the same tangent bound at `x=1/2`. Thus `log(r/p) ≥ −log(p)/2 ≥ 24`, so

```
K(r) ≥ 23r.
```

This weaker rate than the earlier written proof is enough. In particular the formal proof does not need a tight bound on `log 2`.

## Physical integrals and corrections

Use `inward_lattice_to_continuum` from [SharpKLInwardLattice.lean](SharpKLInwardLattice.lean) with cutoff `Y=1`. The two physical half-integrals use respectively `r=t²/2` and `r=1−t²/2`, both `0≤t≤1`, with weight `w(t)=(1−t²/2)^(−1/2)≤sqrt(2)` and multiplier `2sqrt(σ/π)`. The kernel is gated to zero below the mean. For the two mesh terms take just the uniform branch of each min. The variation constant `V=(2sqrt(2)−1)/e` is at most 1.

* **Left, below sqrt(p).** This interval in `t` has length `sqrt(2)p^(1/4)`. Since `F≤1/e`, its contribution is at most `4sqrt(σ/π)p^(1/4)/e ≤ 34·2⁻²⁴ < 1/1000`. Here `sqrt(σ)<17`, `π>1`, and `e>2`.
* **Left, at and above sqrt(p).** Since `F(z) ≤ (2/e)exp(−z/2)`, the integrand is bounded by `(2/e)sqrt(2)exp(−23σt²/4)`. Extend this nonnegative envelope to the positive half-line and use the Gaussian integral. The contribution is at most `4sqrt(2)/(e sqrt(23)) < 1/2`, using `sqrt(2)<3/2`, `e>8/3`, and `sqrt(23)>9/2`.
* **Right half.** Here `r≥1/2≥sqrt(p)`, so `F(σK(r))≤F((23/2)σ)`, by kernel monotonicity above 1. The contribution is at most `2sqrt(2/π) sqrt(σ) F((23/2)σ)`. By [weighted_kernel_anti](SharpKLOutwardFarScalar.lean) the product decreases over the stated tilt window. At `σ=9/25` the argument is `207/50>4`. Since `e⁴>(8/3)⁴>50` and `sqrt(2/π)<1`, the contribution is less than `2·(3/5)·(207/50)/50 < 1/10`.
* **Both mesh errors.** The mesh step `δ=2/n ≤ 2p/512`. Together their contribution is at most `sqrt(σ/π)·4sqrt(δ)·V ≤ 68·2⁻⁵² < 1/1000`.
* **All-success atom.** The tail envelope is at most `1/e` everywhere, so this term is at most `2sqrt(a)/e ≤ sqrt(p) ≤ 2⁻⁴⁸ < 1/1000`, using `a=σ/n≤(288/512)p`.

Adding the five bounds gives the displayed result. This treatment uses no discrete Gaussian summation, no exceptional endpoint reindexing, and no finite certificate in the excluded probability range. For smaller tilt the verified [low-tilt theorem](SharpKLInwardSmallTilt.lean) already handles all `0<p≤1/2` with `np≥512`. Together with the compact Lean theorem, the only high-intensity inward range not covered by these pieces is large tilt; the present small-probability argument still needs Lean assembly.
