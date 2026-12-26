# An explicit (very large) cutoff for the full order-3·2^a comparison

For every integer a≥2^(2^101), the **entire** count g(3·2^a) is strictly below g(2^(a+2)). This is an effective structural specialization of the previously known eventual 2-group domination theorem of Li–Qiao; it does not resolve the missing finite exponents, is not an asserted novelty in asymptotic scope, and is not end-to-end Lean. The cutoff is extremely large because it uses a conservative bounded-defect permutation encoding.

## Explicit classical dyadic type bound

For integer m≥3 one may use
  log₂ g(2^m) ≤ 2m³/27 + 20 m^(8/3).
Here are explicit constants from the existing Sims argument, not a use of an unspecified O-term. The structural presentation results, the alternating-map count, and the two elementary cubic optimization bounds are in [Blackburn–Neumann–Venkataraman, chapter 5 and Appendix A, in Enumeration of Finite Groups](https://www.cambridge.org/core/books/enumeration-of-finite-groups/enumerating-pgroups-upper-bounds/C6FBD5B700B8DCF5AC2BF02816BE0416). We use the exact proof preceding their (5.14), their Proposition 5.5 proof, and Lemmas A.1–A.2. The record-count separation also appears in [Li–Qiao v3, Propositions 2.4–2.5 and the proof-of-Corollary 10.4 estimates](https://arxiv.org/html/2610.14509v3); the exact aggregate bound m^(2m+2) 2^(4m−1) is explicitly stated there even with extra breadth choices, so our recorded choices cost at most 4m² bits. Fixed power words cost at most m², since each of at most m rightsides has ≤2^m normal forms.

In Sims notation put r=r₁, w=r₂, v=s−1, z=m−r−w, with v≤min(r,w). The base-2 log count of commutator arrays, given the recorded data and power words, is at most
  N₂(r,w,s) + binomial(r,2) z + (s w−binomial(v,2))z + s z(z+1)/2.
This is the exact intermediate estimate in the derivation of BNV (5.14), with the last summand rounded upward: the weight-one residue maps give N₂ and their remaining lifts cost binomial(r,2)z, the weight-two generators omit the initial-flag commutations giving s w−binomial(v,2) choices of positions, and the remaining weights use at most the sum of decreasing tail depths over at most z generators times s. Consequently this is at most
  N₂ + r²z/2 + (v w−v²/2)z + v z²/2 + 3m².
Indeed the middle excess is (w+v/2)z and the last excess (z²+s z)/2, together ≤3m² (here s≤m).

For completeness, make the two map-count error constants explicit in the proof of Proposition 5.5. Partition the r coordinates into g₀=ceil(r/f) blocks of size ≤f. When v≤2f, the trivial alternating-map bound binomial(r,2)w is ≤r²(w−v)/2+r² f. Otherwise, the BNV subspace-growth corollary of degree of minimal generating subspace says that each pair of blocks has image span dimension at most w−v+2f; choose a subspace of exactly that dimension containing it. Every pair of coordinates lies in some such union since g₀≥2 in this nontrivial case. Putting f=floor(r^(2/3)), g₀≤3r^(1/3), and using the crude ≤2^(w²) choices per containing subspace, gives
  N₂≤r²(w−v)/2+6m^(8/3).
For f=floor(sqrt(r)) instead, g₀≤f+2≤sqrt(r)+2 (because r≤f²+2f) and binomial(g₀,2)≤(r+3sqrt(r)+2)/2. When v>2f, the number of choices of a containing subspace of dimension p=w−v+2f is ≤2^[p(w−p+2)]≤2^(vw); the first follows from the Gaussian formula (and the dimension-zero case is trivial), the second because f≥1 and p≤w. Thus
  N₂≤r²(w−v)/2+r w v/2+4m^(5/2),
since the extra map term is ≤r² f and the excess in the subspace count is ≤(3sqrt(r)+2)vw/2. When v≤2f the trivial estimate already obeys this inequality.

Now apply BNV Appendix A's exact bounds. Use the latter (sqrt) estimate when r/m≥6/10, where the cubic in their Lemma A.1 is at most 2m³/27; use the former otherwise, where Lemma A.2 bounds the cubic by (72/1000)m³<2m³/27. In both cases the resulting exponent, before adding abelian groups, is bounded by 2m³/27+6m^(8/3)+8m², including the presentation data and power words. The abelian groups add at most 2^m types, so enlarging to 20m^(8/3) safely covers addition of that contribution too. There are no uncomputed quantities in this version of the classical upper bound.

## Splitting nonnormal Sylow-3 groups by movement

Let N=O₂(G), σ a Sylow-3 generator, c=log₂|C_N(σ)|, k=log₂|N|, and μ=k−c. In the two Sylow-2 branches k=a or a−1. If μ=0, the Sylow 3 is normal, as explained in the split-marker packet. If μ≥k/4, use the strongly moving count, whose polynomial deficit against the no-marker reserve directly suffices by a huge margin at the asserted a. Thus it remains to handle 0<μ<k/4, giving μ<c/3. The following three subcases exhaust this.

### Bounded μ≤99

Use erdos1160-bounded-moving-defect-joint-proof.md with D=99 and T=6·2^(2^99−1). Its threshold 10000T³+99 is below 2^(2^101): log₂(10000T³+99)<3·2^99+21<2^101. The high yield exponent minus demand in that proof is at least
  b²/36−(4T²+2T)b−T²−3−10T³ ≥ b²/100
for b≥10000T³. This follows by dividing the linear and constant losses by b² and applying the lower threshold, or direct monotonicity of the shifted quadratic. Thus the high-rank surplus pays a factor 4a+10, not merely the old fixed factor. Its low-rank cubic margin likewise beats 2log₂(4a+10)+1 at this threshold: the term b³/216 in that packet dominates (4T²+1)b+10T³ and the logarithmic term.

### μ≥100 and μ≤c/1000

Use erdos1160-relative-fixed-cohomology-joint-proof.md to encode each category (μ, Sylow-2 branch) over its actual fixed subgroup F of order 2^c. The bound there per F is 2^J with
  J=c²+k²/2+cμ²/3+μ³/32+cμ/2+(7/2)k+6.
Here c≥100000 and k≤1001c/1000. Thus the terms other than the moving cubic bound are ≤151c²/100, while the moving part is ≤μc²/2900 by 1/3000+1/(32·1000²)<1/2900.

Choose rank cutoff d>9c/50 for the high pool. The no-marker inflated construction adds l=μ+2 or μ+3 directions and yields exponent at least
  (81/5000) μc²−2(μ+3)c−(μ+3)²−3 ≥ μc²/62.
The loss is at most 3μc as μ≥100 and μ≤c/1000, and c≥100000. The polar and independence rejection fractions in the referenced proof are each ≤1/4 with these parameters. Subtracting J yields a surplus exceeding c²/20 already at μ=100, by the exact coefficients in the control; this funds the factor 4a+10.

For d≤9c/50, the generic rank-bound cubic exponent is at most 369c³/5000. Counting at most 2^c ranks and multiplying by 2^J gives log demand ≤369c³/5000+c+151c²/100+c³/2900000. Compare against Q(c+l)≥2c³/27, where Q(m)=2m³/27−4m²/9 and l≥4. The difference exceeds c² at c≥100000 and increases after division by c², by the exact inequality checked at 100000 in the control. It pays the same logarithmic square factor as in the former low comparison.

### μ>c/1000 (and still μ<c/3)

No rank stratification is needed. Multiply the same per-F relative count 2^J by the above explicit upper on g(2^c). Put r=μ/c∈[1/1000,1/3]. The cubic increment of 2(c+μ)^3/27 over 2c³/27 is at least (2/9)r c³. The moving cubic cost is at most (r²/3+r³/32)c³≤(1/9+1/288)r c³, leaving at least 31c³/288000. All other terms in J are ≤3c²; the negative quadratic in Q(a+2) costs at most c², since a+2≤c+μ+3≤3c/2 for c≥18. The explicit Sims error adds 20c^(8/3). Since c≥3(a−1)/4≥10^18 here, the remaining deficit still exceeds c³/20000, as checked exactly at c=10^18 after dividing by c³, with errors decreasing thereafter. Thus this entire category count fits in the no-marker reserve with the same logarithmic square factor.

## Final combined accounting

Let Y denote the separate class-two no-marker reserve, at least 2^[E(a+2)−1] with E≥Q. In the last subcase and all previous low categories, our numerical gaps give cost ≤Y/(4a+10)²; the old normal-Sylow-3 low and strongly moving counts also obey that since their fixed polynomial margins grow faster than a in this range. There are at most 2a+2 such categories. Thus the combined low demand is at most Y/(4a+10). At any target rank, every high pool (including the old normal-Sylow-3 competing marker pool) yields at least (4a+10) times its assigned source demand; for the normal contribution this follows from the earlier high surplus d²+10d−8b−20>(5/3)b−20 with b=a−2. High pools need not be disjoint from one another: use the maximum of the factored lower bounds to dominate the sum, since their number per rank is less than 4a+10. At the rank of the class-two reserve, include that last bound (funding all low demand) in the same maximum. Their outputs all lack a split normal C₄ marker and so are disjoint from the direct injection of the remaining normal-Sylow-3 pairs. No constructed output is cyclic, leaving a strict unused dyadic type. This proves the full order-3·2^a inequality at the specified explicit cutoff.

The exact rational constants for the intermediate and large movement subcases can be checked by python3 erdos1160-near-dyadic-full-explicit-control.py. The full argument beyond the scalar checks is in the structural dependency proofs, not Lean.
