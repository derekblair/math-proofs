# Fixed positive nonsquare discriminants: unit-balanced norm searches

For any fixed integer polynomial f(t)=a t²+b t+c with a>0 and positive nonsquare discriminant Δ, and any fixed k≥2, find the least positive t for which 1≤f(t)≤X is k-full, or certify none, in deterministic soft-O(X^ρ_k) bit time and polylogarithmic working bits. Here ρ_k=max_(2≤m≤k) (m−1)/(mk+m(m−1)/2), as in the [negative-discriminant theorem](FIXED-QUADRATIC-NORM.md). This includes the reverse fixed-kernel search for A t²−1 cubefull with fixed nonsquare A in soft-O(X^(1/6)); when the cutoff applies to both neighbors use X−1 as the cutoff on f.

## Principal generators and the unit balance

Let Δ=D d² with D positive and squarefree. In Q(√D), α=(2at+b)+d√D has norm 4a f(t). The two conjugate factors share no prime ideals outside the fixed support over 2aΔ. Outside those primes the norm valuations again transfer to one prime ideal per split rational prime. Apply the same ideal factorization and inverse-class corrections as in the imaginary proof to write
```
α = ε κ ∏_{e=k}^{2k−1} z_e^e
```
with finitely many fixed nonzero κ. Exceptional primes and the supports of denominators and class corrections can all be tested directly on f(t). The condition on α and the norm together recover t and give exact soundness even if ideal membership of the z_e is relaxed as in the negative-discriminant case.

Let η>1 be a generator of the real quadratic unit group modulo sign, with η the value in the chosen positive embedding. Its other embedding has absolute value η^(-1). Adjust each principal generator by a power of η so that η^(-1)≤|z_e/z'_e|<η, where the prime means conjugation. This is possible because each η multiplier changes the ratio by η². It also gives an effective norm-shell test for principalization: after clearing fixed denominators, enumerate the finitely many balanced integral candidates of the exact ideal norm and test whether one lies in the ideal. Class representatives may again be found with the Minkowski bound. See [Conrad's unit theorem notes](https://kconrad.math.uconn.edu/blurbs/gradnumthy/unittheorem.pdf).

The norm budget |N(z)|≤R together with balance puts each embedding in absolute value at most √(ηR). Thus the (possibly half-integral) coefficient pairs lie in a square box of side O_D(√R); test the norm and balance exactly there. The count, time and live coordinate bounds are the same as those of the imaginary norm disc. Also, for all sufficiently large t the absolute ratio of embeddings of α is bounded above and below by fixed positive constants; the finitely many smaller t can simply be checked. Each z_e in the product has bounded absolute ratio, and κ is one of finitely many choices. The leftover unit ε=±η^j therefore has j in a fixed finite interval, independent of X. Consequently the largest free factor and sorted-norm exponent arguments apply unchanged.

## Fixed-row solver in slope charts

For given fixed factors and ε, prescribing the √D coefficient of the product imposes
```
K z^e − K' z'^e = 2d√D.
```
The sign is a plus instead of minus if the real part is the fixed coordinate. After writing z=(u+v√D)/2 and clearing bounded denominators of the coefficient equation, gcd(u,v)^e must divide a fixed nonzero integer, so handle the finite possibilities first. Divide out that gcd, put it in K, and use the coprime coordinates and their larger absolute magnitude q as in the other solver. Both |z| and |z'| are comparable to q by balance. Furthermore |K/K'| is between fixed positive constants and |K'| is bounded away from zero, because each fixed-factor nonzero integral norm is at least 1 in absolute value and each factor is balanced. Therefore
```
(z'/z)^e = K/K' + O(q^(−e))
```
for the minus sign; change the main sign in the plus case. For sufficiently large q the actual balanced quotient is within O(q^(−e)) of a real root of the leading ratio equation: on a fixed compact range away from zero the derivative of the e-th power is bounded away from zero within each sign component. The fixed finite small denominators can be treated literally.

In the two charts u/v and v/u the quotient is a real Möbius transformation with nonzero determinant, and on balanced directions the denominator is uniformly bounded away from zero relative to the larger coordinate. Its inverse is locally Lipschitz uniformly on those directions. Thus the desired rational slope is within O(q^(−e)) of a root of a rational polynomial of degree at most e, obtained by writing the zero-target part of the displayed equation in that chart. Exact fixed-degree root isolation and approximations of error O(1/Q²), with Q derived from the norm box, recover the slopes by the same continued-fraction criterion for e≥3. For e=2 apply the prior bounded-intercept argument. It works here because the homogeneous binary form splits over C into e distinct linear factors (the two embedding coordinates are independent; K,K'≠0), so it is not a nonzero constant on a nonconstant affine line. Check sign, ring membership, balance, positivity, norm bound, the exact coefficient equations and the exceptional valuations upon recovery. Everything per row is polylogarithmic for fixed f and k. No uniform-in-coefficient complexity or result for square discriminants is implied.

## Exact control and its limits

Run `node real_quadratic_balanced_control.js` for Z[√2] and the reverse A=8 case. For α=1+2t√2, t≥1, its absolute embedding ratio is strictly between η^(-1) and η for η=1+√2. The three exponent weights sum to 12, so the leftover unit can be sought among ±η^j for −6≤j≤6. The replay uses exact integer norm and radical comparison, and agrees with literal factorization for all eight cutoffs through 10^7. The first hit is t=39 when the larger endpoint reaches 12168, adjacent to the known cube 12167=23³. This control literally enumerates the free factor; the asymptotic real row solver and general class-group handling above are analytic, not implemented here. Nothing in this note is Lean-verified.
