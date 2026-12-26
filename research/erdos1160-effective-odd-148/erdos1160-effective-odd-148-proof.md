# Erdős #1160: explicit odd-order cutoff 148 via soluble permutation quotients

For every odd integer 1<n≤2^m with m≥148, f(n)<f(2^m), where f counts group isomorphism types. This strengthens the earlier explicit odds cutoff 236. It does not reprove the Li–Qiao general sufficient-large result, settle lower odd m, or cover all orders. The new ingredient controls the Sylow-3 coset quotient in terms of its odd cofactor and bounds the cost of successive cyclic extensions. The only finite replay is exact arithmetic, not a classification of groups.

## A Fitting bound for the quotient

For |G|=3^a b with (b,6)=1, b>1, let P be a Sylow 3-group and N its normal core in G. Then Γ=G/N is faithful soluble transitive of degree b (soluble by Feit–Thompson), with order 3^j b and |N|=3^(a−j). A normal 3-subgroup of Γ has orbit size a power of 3 dividing b, since all its orbits have the same size by transitivity and normality. Thus it acts trivially and is trivial. The Fitting subgroup F of Γ is consequently a nilpotent 3′-group, of order dividing b. The self-centralizing Fitting theorem for finite soluble groups (e.g. Blackburn–Neumann–Venkataraman, [Enumeration of Finite Groups](https://doi.org/10.1017/CBO9780511542756), Corollary 6.5) gives C_Γ(F)≤F, so conjugation implies j≤v₃|Aut(F)|.

Write p^e∥b, all p≥5. The p-Sylow subgroup F_p of F is characteristic, of order at most p^e, and has minimal generator rank d_p≤e. The kernel of Aut(F_p)→GL(d_p,p) is a p-group by Burnside's basis theorem, and |GL(d_p,p)| has 3-adic valuation ∑_{i=1}^{d_p}v₃(p^i−1). Thus
`j ≤ J(b):=Σ_{p^e∥b} Σ_{i=1}^e v₃(p^i−1).`
For ℓ=Ω(b)=∑e, the useful uniform consequence is
`j + ℓ/8 < log₃ b.`
Indeed, if p≡1 mod3, lifting the exponent gives the inner sum e v₃(p−1)+v₃(e!). Since p is odd, 3^v₃(p−1)≤p/2, and v₃(e!)≤e/2. The 3-part times 3^(e/8) is at most p^e·(3^(5/8)/2)^e<p^e. If p≡2 mod3, only even i contribute. With h=floor(e/2), LTE gives h v₃(p²−1)+v₃(h!). Now 8 divides p²−1, and v₃(h!)≤h/2, so the 3-part is at most (p²/8)^h 3^(h/2). When e=2h the extra factor 3^(e/8) still yields <p^e because 3^(3/4)<8; for e=2h+1 the additional 3^(1/8)<p is harmless, including h=0. Multiply over all prime factors.

## Counting lifts of a cyclic-prime subnormal series

Fix a, a cofactor bound b≤B, and integer ℓ,j. Let k=a−j and L=ℓ+j. A composition series of soluble Γ has L cyclic prime factors, exactly j of order 3. Lift the series by inverse images from N to G. For a fixed starting group N of minimal rank d, after i steps the current group M_i has at most d+i generators. An extension by a cyclic prime quotient C_q is specified by the automorphism induced by a generator lift t and its lifted power t^q. For a fixed M_i these possibilities are at most |M_i|^(d+i+1); they determine an extension when realized, because the relations yield normal forms m t^v with 0≤v<q and hence a group of the prescribed size, as in the earlier cutoff-236 packet. The cyclic factor order is part of the composition sequence; the number of possible sequences for a fixed b is at most L!/j!, treating equal odd prime factors as distinct only for the upper bound. We do not count different b together when bounding f(n).

The exponent in base 3 for this product is ∑_{i=0}^{L−1}(d+i+1)log₃|M_i|. For fixed factors this is maximized by placing them in decreasing order: an adjacent interchange changes only the intermediate prefix log, with positive weight. Hence all ℓ primes ≥5 can be assumed first for the upper bound, then the j threes. Put T=ceil(40 log₃ B), computed as a comparison of integer powers. Multiply the prefix log bounds by 40:
- i=0: use 40k exactly.
- 1≤i≤ℓ: use 40k+T−58(ℓ−i), since the remaining ℓ−i factors in b are at least 5 each, and 5^20>3^29.
- i>ℓ: use 40(k+i−ℓ)+T, since there are then exactly i−ℓ 3 factors.

For fixed j,ℓ,d, combine the exponent above with the [earlier elementary Frattini rank bound](../erdos1160-effective-odd-cutoff/erdos1160-effective-odd-248-proof.md), 3^[dk(k−d)/2], also valid with d=0 when k=0 and N=1. The upper bound rounds the multiplicities as follows: add ceil_log₃(L!/j!) for order sequences, ceil_log₃(a+1) for ranks, ceil_log₃(j_max+1) for kernel sizes, and ceil_log₃(ℓ_max+1) for length choices. The last one is harmless even though ℓ is already fixed by b. Here j_max=min(a,floor_log₃ B), ℓ_max=floor_log₅ B, and we exclude j,ℓ with 40j+5ℓ>T by the proved joint bound. The finite checker maximizes the resulting concave quadratic in d and also exhausts every allowed d independently to verify the maximizer. Finally multiply the resulting base-3 exponent by 485/306, an upper bound for log₂3, to obtain the claimed base-2 bound for every eligible b≤B.

## Exact window and external dependencies

Use the preceding [236 packet](../erdos1160-effective-odd-236/erdos1160-effective-odd-236-proof.md) for m≥236. For m=148,…,235 compare all bounds with Higman's explicit E(m), constructed from its admissible r,d choices as in Li–Qiao Proposition 14.5. Pure odd prime powers are handled by f(p^e)≤p^(e³/8+e/3), giving log at most m³/(8ρ²)+m/3, where ρ=84/53. That comparison passes throughout the new window.

For composite orders, use the older prescribed-Sylow bound first. If a=v₃(n)≤A, μ≤max(A,floor(m/σ)), with σ=23/10 and W=AR, R=485/306. For W≤m the convex two-endpoint bound is
`log₂ f(n) ≤ max{ m³/σ², W³/ρ²+(m−W)³/σ² }/8 + (8 max(A,floor(m/σ))+279+1/3)m.`
Here the [sharpened accounting in the proof of BNV Theorem 15.5](../erdos1160-bnv-constant-repair/PROOF.md) gives the prescribed-Sylow factor (the constant 279 used here is conservative), and the earlier packet proves the p-group upper bounds; the gate covers also a=0. For each m take the largest A satisfying this strict comparison, found by finite exact arithmetic. For every remaining a>A with 3^a≤2^m, set B=floor(2^m/3^a); if B<5 the cofactor is 1 and already handled. Otherwise apply the uniform envelope above. The replay certifies all 659 such (m,a) blocks over 18,373 integer (ℓ,j) models. The smallest residual log margin is 830675/102, at m=148,a=79,B=7242028. No cofactor literal is sampled or omitted.

Replay: `python3 erdos1160-effective-odd-148-control.py`. This is a written group-theoretic reduction plus exact rational inequalities, not end-to-end Lean, and no priority claim is made.