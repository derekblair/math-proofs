# Localization and uniqueness of the sharp two-sided binomial KL coefficient

The adjacent Poisson report identifies the exact uniform leading coefficient of the two-sided finite binomial KL moment as
`C₂ = sup_(T>0, 0<p<1) B(T,p)`,
where
`B(T,p) = sqrt(2/pi) T integral_0^(pi/2) exp(−T² d(sin²θ||p)) dθ`.
This supplement proves that B has a unique global maximizer. It is attained at p=1/2 and the unique centered stationary point T* in (1.740, 1.745). In particular
`1.085716060733797650 ≤ C₂ ≤ 1.085776390853355871`.
The original finite binomial extremum need not attain exactly the same p or sample size at any fixed x<1; this is an exact statement of the limiting variational problem. Taking p=1/2 and n∼T*²/(1−x) witnesses the sharp asymptotic constant.

Combining C₂<1.0858 with the prior finite bound
`E exp(x n D) ≤ 2+sqrt(pi)+C₂/sqrt(1−x)`
proves the original two-sided proposed inequality for x≥27/28. The prior one-sided interval x≥77/78 is unchanged. The full conjectures remain open outside their proved regions.

## Excluding the exterior

The established one-sided coefficient satisfies C*<0.5725, L is strictly decreasing after its unique maximum before r=1.45, and B(T,p)≤L(Tb)+L(T(pi/2−b)), b=arcsin sqrt(p). For T≥8 one of the arguments is at least 2pi>6.28. The directed replay gives L(6.28)<0.51204. Hence B<1.08454 for all T≥8. If T≤0.8, the integrand is at most one, giving B≤0.8 sqrt(pi/2)<1.004. For T≤8 and p≤0.005, sin(0.071)≥0.071−0.071³/6>sqrt(0.005), so b<0.071 and the left contribution is at most sqrt(2/pi)Tb<0.798·8·0.071. With C* for the other side this gives B<1.026. Reflect p across 1/2 to handle the other endpoint. These strict upper bounds are below the independent center-lower certificate B(893/500,1/2)>1.08543.

By reflection it suffices to treat p≤1/2. On the remaining compact rectangle [0.8,8]×[0.005,0.5], remove the open target region, allowing its boundary in the exterior tests. The exterior is covered by the three rectangles
`[0.8,1.6]×[0.005,0.5]`, `[1.9,8]×[0.005,0.5]`, and `[1.6,1.9]×[0.005,0.4]`.
The exhaustive interval partition in compact-upper.js certified B<1.08543 on their union. It tests 61,947 boxes, max depth 24, and exits with empty stack. Its largest accepted upper numerator is 1085429959680035348 over 10^18. It is an upper bound on three entire continuous rectangles, not a grid point sample.

For each box upper-bound T by T_hi outside the integral and lower-bound T² by T_lo² in the nonnegative exponent term. At an angular grid cell, the possible q interval is bounded by endpoint sines squared. For each (q,p) rectangle with overlapping intervals min d is zero. Otherwise it is attained at the nearest endpoints, since d decreases as q,p approach each other from separate intervals (differentiate in q and p). Thus a uniform cell envelope follows. The 2,048 equal normalized-angle cells cover the full integration interval. An upper table for exp on a fixed lattice follows from `exp(−h)≤1−h+h²/2`, directed products and monotonicity. Integer interval bounds on log and sine are obtained by short Taylor series with analytic remainders. The branch-and-bound stops only after every accepted box passes the same strict upper threshold.

## Proving uniqueness in the surviving rectangle

Write d=d(q||p), A=T². The sign of the second p derivative of B is the sign of the angular integral of
`exp(−Ad) [A d_p² − d_pp]`,
where `d_p=(p−q)/(p(1−p))` and `d_pp=q/p²+(1−q)/(1−p)²`.
Similarly the sign of the centered second T derivative is the sign of the integral of
`exp(−Ad) [4A d²−6d]`.
The omitted factors are strictly positive and constant over each integral. Differentiation under the integral is valid on this compact interior parameter rectangle: d and its parameter derivatives in these formulas are bounded and continuous up to both angular endpoints with the entropy endpoint convention.

The local checker uses 1,024 equal normalized-angle cells; it partitions p∈[0.4,0.5] into 25 intervals and T∈[1.6,1.9] into 30. The upper d on a rectangle is bounded by its four corner values by separate convexity; the lower bound uses the same nearest-point rule as above. It encloses each derivative integrand on the whole cell. The certified upper bounds on the uniform normalized angular averages are below −0.049 for the p expression on the rectangle, and below −0.055 for the T expression at p=1/2. Thus B is strictly concave in p over the center rectangle (reflection gives the other half); strict symmetry forces the maximizing p to be exactly 1/2. At that p, strict T concavity implies there is at most one critical point in [1.6,1.9]. There is at least one global maximum because all exterior values are below the value at a certified center point and B is continuous on the remaining compact rectangle. It is interior.

Finally, a directed one-dimensional integral replay with 32,768 angle cells bounds B_T(1.740,1/2) below by 290661415928700/10^18 and B_T(1.745,1/2) above by −896613668302704/10^18. Concavity puts B(T*,1/2) below the tangent at T=1.740 plus the maximum displacement 0.005 times the certified positive slope; the value at 1.740 itself gives the lower bound. This yields the enclosure stated above.

## Reproduction and scope

Run `bash path/to/Verify.sh` from a configured Mathlib checkout. The branch-and-bound and Hessian certificates are exact directed BigInt interval arithmetic, independently replayed; printed floating-point previews are not used in any guard. The center-lower and compact certificates verify the rational pi interval by Machin's arctangent identity. The Hessian uses the same pi interval. Log uses atanh range reduction, sine uses the alternating Taylor series and exponential uses its series or an enclosing lattice table. All domains stay within the documented analytic remainder bounds. `ExtremumKernel.lean` independently checks the symmetry/strict-concavity implication and the improved cutoff arithmetic. The global derivative and interval coverage arguments are not an end-to-end Lean proof. See the adjacent reports for primary literature, including [Agrawal](https://arxiv.org/pdf/1904.02291). No priority claim; fresh exact-phrase index search did not establish priority and direct Google was unavailable.
