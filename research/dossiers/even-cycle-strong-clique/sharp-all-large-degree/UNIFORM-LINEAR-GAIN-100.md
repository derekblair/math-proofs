# A sharper linear degree cutoff for even-cycle-free strong cliques

Put K=k−1 and g=max(1,floor(K/100)). For every k≥4 the exact strong-clique maximum of finite C₂ₖ-free graphs is (2k−1)Δ−binom(2k−1,2) for Δ≥7K−g. This refines the [published draft's denominator-256 argument](https://github.com/derekblair/math-proofs/blob/0b9ad98338268bd09f20d47e025ac1926b55a74f/research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/UNIFORM-LINEAR-GAIN.md). The structural proof is the same. The sharper split and pool threshold are given here so they can be independently checked and formalized.

For K<200, use the existing unconditional Lean upper bound at 7K−1. Let K≥200, so g=floor(K/100)≥2. Write n=2K+1, q for the number of heavy roots, and ℓ=n−q. The all-heavy and ℓ=1 branches are unchanged (the latter has cutoff 4k−2). As in the original proof, the upper-bound argument starts from a 7K-per-deficit-slot budget and seeks a saving of gℓ.

## The larger deficits

If ℓ≥2g+2 and q≥2, the refined light-pair saving is at least

    (ℓ−a)(ℓ−2) + binom(a,2) ≥ binom(ℓ,2)−1,

where a is the number of large pairs. To check the minimum, put x=ℓ−a. The expression is binom(ℓ,2)+x(x−3)/2, minimized at x=1 or 2. Therefore the per-slot saving is at least (ℓ−1)/2−1/ℓ≥g. If q≤1 then ℓ≥2K and ℓ≥8. The weaker bound binom(ℓ,2)−6 from the previous proof still gives per-slot saving at least ℓ/2−2≥K−2≥g.

## The smaller deficits

Suppose 2≤ℓ≤2g+1, so q≥198g>k. Take D=floor(21q/100). Remove the h roots of missing degree greater than D, with h≤floor(ℓq/(D+1))<100ℓ/21. Take a maximal matching in the missing graph on the remaining roots. If it has at least ℓ+h edges, follow the existing contraction proof. For the minimum-degree requirement it suffices to check q−ℓ−2h−1≥4D. We have q≥79ℓ+1 because 200g≥80ℓ for g≥2. Hence

    (4/25)q ≥ (316/25)ℓ+4/25 > (1+200/21)ℓ+1

for ℓ≥2. This verifies the requirement since 4D≤(21/25)q. The prescribed-endpoint path then saves q−h−1>2K−6ℓ≥188g−6>g per deficit slot.

Otherwise the removed roots and maximal matching endpoints form a vertex cover C of the missing graph, with c=|C|≤2ℓ+3h−2. The ordinary clique L outside C has b=q−c roots. Use m₀=floor(ℓ/3)+1 and s=floor(ℓ/2). The rich-port construction from the original draft needs only

    T = 2c+2m₀,             q ≥ 5c+4m₀+s.

If g≥3 then q≥84ℓ, since 200g+1≥85(2g+1). The right side of the required cover inequality is smaller than 84ℓ because c<(2+300/21)ℓ−2, m₀≤ℓ/3+1 and s≤ℓ/2. If g=2 then q≥396 and ℓ≤5. For ℓ=5 we have h≤23, c≤77 and 5c+4m₀+s≤395. For ℓ≤4 we have h≤19, c≤63 and 5c+4m₀+s≤325. This completes both windows.

Here is the explicit resource check after lowering T. The cover inequality gives b≥2T+s. If s+1 vertices are forced (each has fewer than T ordinary L-neighbors), every required common-pair pool has size at least b−2(T−1)≥s+2. Individual pools at the ends are at least this large. Greedy selection works for the alternating missing path and excludes s+1 forced vertices. The rich ports each have more than q/2−c≥2m₀ usable mates in L, so the earlier rich-pair allocation uses at most 2m₀ roots. Each hub has a pool of size at least T, whether ordinary or forced; a forced hub has at least b−T+1 missing neighbors in L. The final triple selection forbids at most 2m₀+2c−1 roots, so T suffices by greed. At least four spare clique roots remain beyond all allocations. Indeed b−2c−2m₀≥2c+2m₀+s≥4 except possibly when c=0, m₀=1, s=1. In that case b=q≥396 and the claim also follows. This allows omitting j≤2 roots while retaining two distinct closing anchors. The allocation order matters: choose rich-port endpoints first, then use the larger hub pools to avoid them. Thus the old block cycle argument applies unchanged and forbids more than floor(ℓ/3) rich pairs. The nonrich slots save at least ℓq/3≥gℓ, since q≥198g.

These cases give the claimed upper bound. The original attaining construction is unchanged and Lean-verified at the stated degrees. This is a written extension with exact arithmetic controls, with no new Lean claim. The [independent control](check-linear-gain-100.py) checks the adjustments with integer arithmetic and directly minimizes the large-deficit objective over every possible count of large pairs in a finite window. The inequalities in this note, not the finite checks, cover the unbounded parameters.

