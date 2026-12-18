# Uniform comparison for primes q congruent to 5 modulo 8

For every prime q≡5 (mod 8) and a≥0, g(q·2^a)<g(2^(a+ceil(log₂ q))). For q>5 the stronger right side g(2^(a+4)) suffices. The case q=5 is the separately completed full cofactor-5 packet. This is an exact written counting proof, not a Lean formalization or a resolution of full Erdős #1160; prior eventual dominance is attributed to Li–Qiao arXiv:2610.14509v3.

Let e=ord_q(2). By q≡5 mod8, 2 is a quadratic nonresidue and v₂(q−1)=2. Thus v₂(e)=2. For q>5 we have e≥12 (e=4 forces a prime divisor of 15). Also q≥13, hence ceil(log₂ q)≥4. Every nontrivial simple is self-dual, and any order-2^j subgroup (j≤2) of Aut Cq lies in <2>, so on each irreducible type its field-power action has the same order 2^j and preserves the type. The Fitting quotient Cq⋊C_(2^j) and normalizer lifting are as in the general large-prime argument. In particular no splitting over the fixed centralizer C is used.

For m=log₂[N:C]=0, the source types are exactly the normal-Sylow-q marks B→C4 on ordinary 2-bases of order 2^a, the same as normal-Sylow-5. By the strict completed cofactor-5 comparison their count is below g(2^(a+3)). Append C₂ injectively by finite direct-factor cancellation. This occupies strictly fewer than the split-C₂ reservoir at order 2^(a+4). The marked and clean good forms below are all nonsplit by the polar contraction test. For a<12, there is no moving case.

## Moving upper before and after fixing C

Use m=e(T+Y)≥12 and c=k−m, k=a−j. The universal Frattini tower's mixed and moving exponent is at most cm²/(2e)+m³/(8e)+m²/4. This includes the e/2 contribution to the fixed H² of a self-dual moving kernel, by the bound e[x(T²/2+TY+Y/2)+s(TY+Y²/2)]≤(e/2)cr². The raw pure fixed cost is ≤c²(c+1)/8; the relative cost instead consists of c² flags and g(2^c) as in the previous proof. This uses the corrected even-e tower proof and not the odd-e formula.

On the fixed head of dimension s, a signed lift τ has Jordan blocks of length ≤4. The centralizer orbit count bounds choices by (s+1)^4 2^(3s²/4+8) as in the cofactor-5 proof. For each moving simple type of multiplicity t, τ is semilinear for the prescribed field automorphism of order 2^j and has square or fourth power identity on the head. Finite-field descent gives |GL(t,2^e)|/|GL(t,2^(e/2^j))|≤2^(3et²/4+2) for t>0. The total moving projection is ≤3eT²/4+2T, and lifts T(x+eY) as usual. Since 3T²/4+TY≤3(T+Y)²/4, moving projection+lifts ≤3m²/(4e)+cm/e+2T. The fixed lift charge sx combines with the fixed projection ≤.75c², and record w∈C separately. Type labels cost ≤m bits and order words ≤a. Summing branch and head counts gives additive ≤a+m+7ceilLog₂(a+1)+12+c+m/6 outside the quadratic/cubic terms.

The exact finite checker 12≤a≤255 takes c=a−m for all branches, loops over all m≥12 (even impossible values are allowed), and uses common integer outward exponents
  mixed/moving = cm²/24 + m³/96 + m²/4,
  signed       = 3c²/4 + m²/16 + cm/12
and that additive term. It minimizes raw versus the relative exact integer BNV presentation count with flags, then sums all mass strata using their count. Clean at target a+4 dominates; exact minimum slack 60 bits at a=m=12. No rank receiver is required in these finite rows.

## Analytic remainder a≥256

Use the same split virtual-defect comparison to the cofactor-7 analytic proof, r₀=m/3, with the corrected BNV middle allowance at integer c≥194. Our leading mixed/moving exponents cm²/24+m³/96 are below its cm²/6+m³/36 in every mass range. In the middle .09a<m<.24k the remaining quadratic (over flags and base BNV) .75c²+.3125m²+cm/12≤(5/6)a² by convexity and c≤.91a. In the high m≥.24k its raw counterpart .875c²+.3125m²+cm/12 is also ≤(5/6)a² with c≤.76k. Additive terms including mass sum are <4a for a≥256. Thus both clean-share inequalities transfer (the clean bound at a+4 is at least the one at a+3).

Low m≤.09a use exactly the kernel-first marked count, with preserving exponent β=er(r−1)/2≤m²/24, and multiplier rank λ≤er²/2≤m²/24, using Y²≥Y for fixed H² contributions. The signed group adds at most 2 to the exponent and normalizes into a fixed Sylow by a σ-preserving conjugator, since the latter Sylow surjects to the signed quotient. Chart moving-only bound c=0 is m³/96+m²/4, and pay m bits for type labels. The per-base rank-d marker is at most
λb+min(b,β)b+(β+2)d+m³/96+m²/4+2min(b,β)+2r+m+5ceilLog₂(a+1)+2,
where b=a−m and r=m/e. All multiplier terms are charged into K, not into the full normalizer, and glue uses actual J as in the prior kernel-first proof. At d=.32a this is <.12m²a by the exact Fraction checker, and the same bound holds below. Hence unfunded low ranks lie under the old BNV rational mesh since .12m²a<3.36r₀²a. For above-boundary ranks use ℓ=m+4 at a+4. The logarithmic reserve is at least (m/2)d²−2ℓb−ℓ²−3. Good support holds at .32a by the earlier stronger q5 estimate (here ℓ≤(4/3)m). Including the a+3 share, the normalized funding losses are <.32²/2 (exact 3645297/163840000), and the reserve difference grows above the boundary because md>β+2. At a fixed target rank at most a+4 mass and clean demands overlap, paid by the given multiplicative share. Different ranks are disjoint. No same-rank disjointness is assumed.

This proves the moving population fits the good-form reservoir at a+4. Adding the strict split pool proves the complete comparison there. Finally append C₂^(ceil(log₂ q)−4) injectively to give the desired target order.

Prerequisites: cofactor-5 complete scope bridge proof fbad002eff52a088aaf60cacfbecf1335660d55697197eac302a557c68ddfa6b and its explicit tail/small packet; corrected even-e uniform proof 5f4eef84cc8d1da5460abb81bb2ce34478b80fda522e199aae6f17832eed0522; cofactor-7 analytic tail fd5c824e955235ca8b0b2f4a36f86f57909e7d987dae39ad30a41d583732e7c4 plus the small-c correction.
