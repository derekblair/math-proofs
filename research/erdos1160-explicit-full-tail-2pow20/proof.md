# Explicit full near-dyadic tail at a ≥ 2²⁰

For every integer a≥1,048,576, g(3·2^a)<g(2^(a+2)), where g counts finite-group isomorphism types. This is a refinement of the sealed 2²² benchmark, not a first eventual theorem or a solution of the intervening finite range. [Li–Qiao v3](https://arxiv.org/html/2610.14509v3) already proves eventual comparison; its uniform linear-error constants are not used. This proof uses the existing structural and marked-receiver results, reviewed separately from the scalar replay. No end-to-end Lean claim.

## Pinned dependencies and unchanged structural scope

As base dependency use the sealed 2²² proof, control, and replay with SHA-256 respectively:
```
fea65eb513898d900bbe6c8084851384b00ab5fe497537c379371a91a5cd19f1  full-tail-2pow22-proof.md
ccd9c22aa54cfeacc8f0245b4464e638ba140ea554dda8c9001fe6fe47e4bc26  full-tail-2pow22-control.py
f4416fbc96019d8f2e3934c0a4215b74cbe56bc65f8ce96e2f7be59648e23011  full-tail-2pow22-REPLAY.log
```
The portable 2²² package's SOURCE.sha256 has SHA-256 51ea8b7e5ff1d8f311567decb574b58b2a86a2dfa8e3c0f3f5956d07f4db1b4c. These are the named erdos1160 companion artifacts, with the prefix elided in this table. In particular we keep its structural partition, low rank marking and quadratic extension receiver, both Sylow-two branches, old weighted-four and split-marker constructions, high-defect count, and final same-rank accounting. The changes below only sharpen the *middle unweighted* comparison and extend the *low arithmetic* to the smaller endpoint. The inherited machinery has no other numerical threshold above 2²⁰ in the ranges in which we apply it: the relative fixed-subgroup count needs k≥79, the high-defect count uses a≥240, the old weighted-four and clean lower are valid at these large a, and law-of-small-rank allocation is checked explicitly below.

Write k=a−p, p∈{0,1}, r half the exponent of [O₂(G):C_(O₂(G))(σ)], and c=k−2r. The old capacities handle normal Sylow 3 (r=0) and both r=1 branches. For 2≤r≤3a/250 use the actual dyadic base at b=a−2r (the fixed subgroup or the index-two normalizer quotient), as in the pinned rank-mark theorem. For r≥k/10 use the high-defect absolute result. Unassigned r are strictly in 3a/250<r<k/10; hence 4a/5−1<c≤(122/125)a and in particular c≥6⁶. The middle estimate uses the actual centralizer of order 2^c in BOTH cases, never the overgroup of order 2^b.

## A small-head cubic improvement, retaining the separate two estimates

In the Sims–Blackburn–Neumann–Venkataraman data for a dyadic group of order 2^m, normalize x=R/m, w=W/m, z=1−x−w, v=V/m, and b'=1−x. Thus 0≤v≤min(x,w). The normalized small-block cubic is
```
C = [x²b' + v(b'²−x²) − v w² − v²(b'−w)]/2.
```
Because w≥v the last two terms together cost at least v²b'. Thus C≤[x²b'+v(1−2x)−v²b']/2. If x≤2/7, the latter quadratic is increasing up to v=x (its derivative there has numerator 1−4x+2x²≥1/49), and at v=x it is x(1−2x)/2≤1/16. If 2/7≤x≤1/2, relax v and maximize the quadratic over the real line, giving (x²+b'²)²/(8b'). The following exact upper bounds on the three subintervals use x²+(1−x)² decreasing on [0,1/2]:
* On [2/7,1/3], at most (29/49)²/(16/3)<9/125.
* On [1/3,2/5], at most (5/9)²/(24/5)<9/125.
* On [2/5,1/2], at most (13/25)²/4<9/125.
If 1/2≤x≤3/5, the v terms cannot help and x²(1−x)/2 is increasing, at most 9/125. This proves the small-block cubic cap 9/125 independently of Appendix A.

The large-block cubic adds xwv/2. Its linear coefficient of v is (b'²−w²−x²+xw)/2≤(b'²−3x²/4)/2, negative for x≥3/5; the quadratic term is also nonpositive. Hence it is at most x²(1−x)/2≤2/27. The unweighted map-count errors in the 2²² bundle now stay separate: at small head <3/5 they are bounded by (7/10)m^(8/3), at large head by 4m^(5/2). For small R<8 the previously charged m² still covers use of the trivial map bound for m≥25. The recorded presentation, powers and commutator error remain ≤9m² and the abelian count adds at most one bit to the total by giving it its own summand. Equivalently, for m≥6⁶, the common maximum of the two branch estimates may be used with an additive one bit (first sum every marked nonabelian presentation using its uniformly bounded maximum; then add abelian types). Replacing the cubic caps does not change any of the structural presentation families.

## Middle margin at 2²⁰

The relative-cohomology count over each fixed actual centralizer, with k≤a and c≤a−2r, costs
```
J = c²+k²/2 + c(2r)²/3+(2r)³/32 + cr+(7/2)k+6.
```
As in the pinned proof, the leading terms 2c³/27+c(2r)²/3+(2r)³/32 are at most 2a³/27−a³D(r/a), where D(u)=u(4/9−20u/9+325u²/108). On [3/250,1/10] its derivative decreases and remains positive, and D(3/250)=37639/7500000>1/200.

Take u=c/a≤122/125. At a≥2²⁰, 101³≤a. Relative to 2c³/27 the small-head cap saves (7/3375)c³; its positive error contributes at most (7/1010)u²a³ (using u^(8/3)≤u²). Its net normalized excess is bounded by
```
E(u) = (7/1010)u² − (7/3375)u³.
```
The derivative is nonnegative on [0,1] since 2(7/1010)−3(7/3375)>0. Thus E≤E(122/125)=3111626714/665771484375<24/5000. The large-head error contributes at most 4a^(5/2)≤a³/256<24a³/5000. Both nonabelian branches consequently keep cubic saving at least 1/5000 from the full clean scale. Adding abelian types separately is already accounted by the one bit above. The lower-order per-category terms (including the 9c² and the abelian bit) are at most (53/5)a²+(7/2)a+7. Summing 2(a+1) categories adds at most a+1 bits. For a≥2²⁰ these costs are ≤11a². Hence the complete middle total has log at most
```
2a³/27 − a³/5000 + 11a².
```

## Low marking and both funded ranks at the smaller endpoint

The group-theoretic rank-mark bound is unchanged. For clarity, the short orbit argument still uses that the C-orbits of nonidentity σ-differences are permuted by σ in triples: any σ-stable orbit has 2-power size and hence a σ-fixed point, impossible. Marking A's central stem kernel uses the σ-fixed integral multiplier map, with vanishing invariant Ext, and determines the lift up to the named conjugacies. J=A∩C, not only its subgroup I from the core, is identified in the semidirect quotient. For the S₃ branch the complement splits only over the odd Sylow 3; the actual base P has index-two kernel C. All these steps are independent of a. The resulting upper bounds on the two regimes' marked demand are:
* For 2≤r≤2√a, at most 7r²a bits per base. This follows from j*≤min(b,2r²), d≤a, 2log₂(a+1)≤2a, and r≤3a/250 in the inherited exact mark formula. Receiver threshold d≥4√(ra) still gives supply log at least 13r²a−9r²−3, so surplus exceeds log₂(a+2). For unfunded d instead use d/a≤4√2·a^(−1/4)≤√2/8<9/50. Since b≤a and d/a≤1/2, raw rank enumeration costs at most (369/5000)a³. The short regime mark cost is at most 28a².
* For 2√a≤r≤3a/250, at most (23/10)r²a+2r²d bits per base by the same mark formula: j*b≤a²≤r²a/4, r³/4≤(3/1000)r²a, other lower terms≤r²a/100. The receiver at d≥√(3ra) loses at most (5/r+10/a)r²a≤(5/2048+10/2²⁰)r²a<r²a/100 beyond r d². At its boundary d₀/a≤19/100, and r d²−2r²d increases for d≥d₀≥r. Hence r d²−2r²d≥(3−38/100)r²a throughout, funding the mark with more than log₂(a+2) bits in surplus. For unfunded long-low d use the two prior expressions: (231/3200+53/200000)a³ if r≤a/100; ([19/100][49/50][79/100]/2+[67/25][3/250]²)a³ otherwise. The second expression bounds the raw factor by first maximizing b at 49a/50 and then d at 19a/100; the raw function is increasing in that d range. The mark bound uses d≤19a/100. Both bounds hold without changing group assumptions.

For either funded threshold, d²≥32a and the good-form conditions still follow: l=2r+2≥6 and d≥4 give the polar rejection at most 1/4; n−e=d(d+1)/2−(b−d)≥15a≥l+2 gives the inflation-dependence rejection at most 1/4. The receiver still counts distinct targets across all bases of a given rank using the same automorphism and central-kernel fibre bounds. It uses the same binary form spaces. Every unallocated subcase is bounded in log by (37/500)a³ after the outer 2log₂(a+1)+1≤2a+1 bits; exact endpoint checks and monotonically vanishing normalized errors establish the uniform assertion.

## Final strictness and what was verified

The clean no-split dyadic pool has log at least 2a³/27−a−3. Each of the middle, low, old weighted-four absolute term 5a³/72+2a+2, and high-defect term (281/4000)a³+(7/8)a²+4a+3 is at least a² below the clean lower scale at a≥2²⁰. Normalize each difference by a²: its linear term in a has positive slope and its inverse powers decrease in magnitude, so checking the lower endpoint suffices. The four counts therefore sum to less than 1/(a+2) of the clean pool (two bits for summing four, plus log₂(a+2)≤a). Treat their sum as one demand at the clean rank.

At every funded rank in either low regime, the old-four sufficient surplus d²+11d−9(a−2)−23≥log₂(a+2) follows from d²≥32a and log₂(a+2)≤a. It also holds at the clean rank k₀≥(2a+1)/3. Unshared old ranks need only their prior allocation. At a shared rank, at most a+2 demands each have that multiplicative reserve in the one common no-split universe; taking the maximum of these lower bounds funds their sum without supposing artificially disjoint target sets. Different ranks are disjoint, the earlier split-marker image is disjoint from the no-split universe, and the cyclic target is unused. This gives strictness in both source branches simultaneously.

The exact replay uses rational scalar comparisons only. The proof of group chart marking, the no-split quadratic extension receiver, and its joint orbit/fibre accounting are written structural proof obligations inherited from the pinned 2²² dependencies. Neither completion of any smaller finite gap nor publication priority is inferred.
