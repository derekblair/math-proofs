# An analytic replacement for the Poisson cubic census

For P distributed as Poisson(q), q>0, let B(q)=E[(q−P)₊³]/q². Then

    B(q) ≤ exp(−1) < 37/100.

Equality is attained at q=1, where only P=0 contributes. This replaces all 3,328 rational boxes in the Poisson-cubic portion of [the small-tilt proof](SMALL-PARAMETER.md). The result controls this auxiliary statistic, not the binomial MGF directly.

## Derivation

On a unit interval m≤q≤m+1 put d=q−m, let p_m be the mass at m, and let F be the sum of the masses below m. Applying k p_k=q p_(k−1) to the finite sums gives E[(q−P)₊]=q p_m and

    q B(q) = E[(q−P)₊² − (q−P−1)₊²]
           = 2 q p_m − F − (2d−d²) p_m.

For k<m the difference of squares is 2(q−k)−1; for k=m it is d². Differentiation, using p_m'=(m/q−1)p_m and F'=−p_(m−1), gives for m≥1:

    q² B'(q) = F − (m−d²(1−d)) p_m.

If m≥2, each mass below m is at most p_m, and p_0=p_1/q≤p_m/2. Thus F≤(m−1/2)p_m, while d²(1−d)≤1/4. For m=1, F=p_1/q, and q d²(1−d)=d²(1−d²)≤d. Both give nonpositive derivative. The formulas agree at adjoining integers. On (0,1] the expression is q exp(−q)≤exp(−1). The rational comparison exp(−1)<37/100 follows from the first five terms of the exponential series at one.

## Lean

`PoissonCubicAnalytic.lean` checks the summation-by-parts formula, derivative, interval monotonicity and agreement, the rational cap, and the literal count-sum theorem `poisson_lower_cubic_sharp`. Replay with `lake env lean PoissonCubicAnalytic.lean` on Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. SHA-256: `bede14bfef7000c830102830fcf6e88994b0bac41526e84de8d54b7eca18f587`. Only `propext`, `Classical.choice`, and `Quot.sound` appear in the proof. The convex comparison from the binomial cubic to the Poisson cubic and the small-tilt MGF assembly remain to be checked.
