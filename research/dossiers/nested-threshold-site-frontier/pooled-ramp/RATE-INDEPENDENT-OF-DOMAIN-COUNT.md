# Remove total domain count from the per-slot share size

Use the [many-domain coverage model](MANY-DOMAIN-COVERAGE-AND-COMPOUND-CODE.md) with m domains, up to t whole domains exposed, up to d whole domains unavailable, an additional c-site disclosure budget, and an additional f-site outage budget. Write r=m−t−d≥1. Every r-set of domains must meet at least c+f+1 physical sites, and that condition is still exact. The earlier compound realization used binom(m−1,r−1) field evaluations per slot.

**New bound.** The same coverage conditions can always be realized with only **binom(r+t−1,r−1)** field evaluations per slot. For fixed t and r the bound does not grow with m at all. It uses deterministic explicit public coordinates, with no generic interpolation setup, and polynomial-time reconstruction in the explicitly represented code dimension, domain count, and number of sites. It also supports marked erasures and arbitrary erroneous site replies by replacing f with e+2b in the coverage condition and using scalar Reed–Solomon decoders. There is no claim of share-size optimality, new primitive, deployment safety, active computational confidentiality, or independent/Lean validation.

Examples:
- Two fully exposed domains, two whole outages, eight domains: r=4. Ten field evaluations per slot replace 35 in the earlier compound construction or 350 in the separate-coalition realization. The same prior 144-site, 256-slot layout still reaches 40 further site outages.
- With 64 domains, up to one exposed and 60 unavailable, r=3; any four surviving domains suffice when the specified three-domain coverage holds. Three field evaluations replace 1,953 in the earlier construction. This illustrates scaling in m at fixed r,t, not a measured cost.
- Four domains, t=d=1, r=2: two evaluations for the one-domain-out mode, agreeing in size with the earlier special construction. No new guarantee for an all-online mode is inferred without separately analyzing that mode.

## Construction

Take a field with at least m+r scalars to label domains and reserve r extra domain tags, and at least N distinct nonzero points for N sites. Use the Vandermonde column
```
v(a) = (1,a,…,a^(r+t−1)) in V=F^(r+t).
```
Assign distinct tags a_i to all domains and distinct unused tags z_1,…,z_r to the secret. Use the common linear-observable space W=the r-th exterior power of V. Define
```
α = v(z_1) ∧ … ∧ v(z_r) in W,
W_i = v(a_i) ∧ (the (r−1)-st exterior power of V).
```
Each W_i has dimension binom(r+t−1,r−1), by extending its nonzero generator v(a_i) to a basis of V and writing the exterior monomials that include that generator. Choose a vector polynomial Y(X) taking values in the **dual** W*, of degree at most c. Choose uniformly subject only to Y(0)(α)=S. Equivalently take P(X)=Y(X)(α) uniform with constant term S and all other coordinate polynomials independently uniform in any basis beginning with α. A slot of domain i at public point x stores Y(x) on a fixed public basis of W_i. The bases can be computed by ordinary row reduction of exterior monomials.

## Decoding

Let T be a surviving r+t domains (discard surplus survivor domains if necessary). The r+t Vandermonde columns v(a_i), i∈T, form a basis of V. Their r-fold wedges w_U indexed by U⊆T, |U|=r, form a basis of W. Importantly w_U belongs to every W_i with i∈U: move that factor to the first wedge position, absorbing the sign. Every physical site meeting U therefore supplies Y(x)(w_U) under any surviving U slot at that site; multiple copies are evaluations of the same scalar observable. By coverage, after f site outages there are at least c+1 distinct evaluations for every U. Interpolate those scalar polynomials, recover Y(0) in the wedge basis, and read Y(0)(α). In mixed-fault decoding a fixed representative per U-site still incurs at most b bad positions and scalar decoding handles c+1+e+2b starting coverage. Up-front whole-domain outage removes only those slots, not all colocated domains.

## Privacy

Let G be a set of t exposed domains, and V_G the span of their Vandermonde columns (dimension t). Grant all polynomial evaluations of the observable subspaces of those domains, i.e. grant Y on the subspace
```
W_G = V_G ∧ (the (r−1)-st exterior power of V).
```
The natural exterior-power projection onto the r-th exterior power of V/V_G has exactly W_G as kernel: in a basis extending V_G, precisely the exterior monomials containing a V_G basis vector are killed. Its image has dimension one. Moreover α survives in the quotient because the t exposed tags and the r extra tags give an invertible Vandermonde matrix together. Thus W=W_G⊕span(α). Under the sampling rule, the full polynomial on W_G is independent of P, including the secret. Once it is granted, any further observation at a site x is a known linear functional of W_G values plus a fixed multiple of P(x). A site with many domain slots or fields still reveals at most one additional distinct evaluation of P. At most c evaluations of a degree-at-most-c polynomial at nonzero distinct points are independent of its fixed constant term. The same conclusion holds for adaptive choice with the same exposure bound by conditioning on a fixed transcript path. Fewer than t domains may be padded to t.

This compresses **which observables are stored**, not merely how the earlier per-coalition gate formula is written: all r-set observables incident to one domain are recovered from one public basis of W_i at each site. The layout lower bound is unchanged. In particular, no proof requires a field extension whose degree depends on the number of erasure masks.

## Verification status

Exact GF(257) controls for every feasible t,r with 3≤m≤7: 320 local row ranks, 739 exposure spaces of codimension one with the secret direction complementary, and 521 complete survivor wedge bases. The general result is written mathematics, not Lean-verified or independently reviewed; no novelty is claimed for Shamir, Reed–Solomon decoding, Vandermonde matrices, or exterior powers themselves. A finite-field sizing example does not establish a deployment-ready secure protocol.
