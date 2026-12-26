# Mixed fixed/moving Frattini recursion with a retained elementary factor

This is an independent normal-Sylow-2 group-and-action counting bound; it does not retain a projected transposition marking. Let Q=E_l×B with E elementary F₂ dimension ℓ and σ acting identically on it and as an odd automorphism of order three on B. Write the whole Frattini head as S^s⊕W^t; it retains this representation through the central Frattini steps. Let m and v upper bound the fixed dimension in H²(Q,F₂) and its moving multiplicity, respectively. Let h=s−ℓ and P=ℓ(ℓ+1)/2.

## Fixed central step
A fixed class decomposes into its pure E quadratic, its cross E^*⊗H¹(B)^σ, and a pure B class. Choose a canonical pure quadratic under GL(E). If it has support size k in a direct summand (so r₀=ℓ−k other elementary coordinates do not appear), the subgroup GL(r₀) fixes this chosen pure quadratic and can normalize the cross on that residual E by its image subspace in the h-dimensional fixed one-cohomology of B. If that cross has rank r, there are at most Gaussian(h,r) such normalized possibilities. Its kernel leaves a factor E of dimension r₀−r in the new group. All other cross and pure B labels cost at most 2^(m−P−r₀h). This counts isotypes over a fixed representative base action with no requirement of remaining basis flags.

If the pure class q|E is nonzero, multiplication H¹(Q)→H³(Q) by q is injective: any syzygy first restricts to the pure polynomial E ring and kills its E-linear coefficient; the remaining E²/B¹ component kills the residual B linear coefficient by q|E≠0. The degree-two LHS then has only the inflated quotient and at most one fixed kernel square. Therefore the new fixed dimension is at most m, and moving multiplicity remains at most v. If Sq¹(q|E) is not divisible by q|E, that square dies as well (restrict the Kudo transgression obstruction to E), giving m−1. When pure q|E=0, use the old coarse cohomology increases (s,t), valid even when the cross is zero. Non-Frattini zero extension candidates in the arithmetic overcount are not used to alter the inductive head.

Use one nonzero pure rank-zero square (support1, no forced H² loss). At each even polar rank r>=2, a nonsplit nondegenerate part (support r) forces loss1; a split one (support r) forces loss1 at rank>=4, and at rank2 leave loss0; a nonzero radical square, when present (support r+1), forces loss1. These are all possibilities by normal form over F₂: when the radical square is nonzero, shifting the complement along that radical line adjusts any square covector, removing the Arf ambiguity. In rank>=4, divisibility of Sq¹(q_E) by q_E would yield Sq¹(q_E)=l q_E with linear l, so restricting to ker(l) gives polar rank<=2, contradiction. In rank2 the nonsplit derivative is xy(x+y), which does not contain the anisotropic quadratic factor; the radical-square form xy+z² also cannot divide that derivative (which has no z). The hyperbolic rank-two form xy is the exceptional divisible form. For nonzero square q_E=l², its derivative is zero.

## Moving central step
An equivariant moving-W kernel has degree-two class parameters of binary dimension at most 2v. Its cross part with E is an arbitrary map E→F₂^(2t), because the moving H¹(B) module has t copies of W and each equivariant endomorphism of W has binary dimension two. Normalize this map by GL(E) to its r-dimensional image (at most Gaussian(2t,r) possibilities), leaving factor E_(ℓ−r); the rest costs at most 2^[2(v−tℓ)]. The old unconditional moving increments (2t+1,s+t) remain sufficient, regardless of any singular first-W shape. After no remaining W steps, invoke the earlier fixed-only E-factor tail bound. The group/action count at each state is the minimum of this classwise split recurrence and the ordinary raw tower. In a possible further refinement, an exactly normalized first moving W may be charged by its seven t=1 profiles from the earlier proof, with the new recursion only on the remaining steps. No projected τ arithmetic is changed by this lemma.

All integer formulas are exact upper counts; the result is independent of any particular finite order, but its separate use does not establish a complete new comparison.

# Full finite a=40 allocation

With the preceding mixed recurrence, this packet verifies g(3·2^40)<g(2^42). The proof builds on a=39 and does not claim an unrestricted theorem or end-to-end Lean verification. The receiver and S₃ transfer use no new group classification.

For the normal residual, apply the mixed recursion only in the positive-moving defect-six bins t+y=3, y>0, s=13,…,20, taking the minimum of the old independent normal upper and the new recurrence. Its initial state is the elementary head with ℓ=s, m=s(s+1)/2+t², v=st+t(t+1)/2. The maximum of the tightened bins is still (s,t,x,y)=(16,1,18,2), bit length4717; adjacent t=2,y=1 improves from 4719 to 4701, and s=17,t=1,y=2 from 4716 to 4699. Other bins continue to use the previously verified formulas. The normal code skips only the already funded t+y=2 bins with s=12,…,22; all other normal bins are counted.

The variable weighted six receiver from a=39 applies to base order 2^36, dyadic target 2^42, and shared ranks d=10,…,26, disjoint from clean main rank27. The old four receiver at the same ranks is again doubled. The exact replay gives reserve floor 4719, L bit length4441, and derived-marker cuts (10,16),(11,17). The six receiver charges the exceptional weighted (c,z) leftovers to the main reserve exactly once; combined bit length4284. The independent sum for each z uses pureweighted from the pinned a=39 normal source; the new mixed recurrence is not used for this weighted six allocator. At all ranks the same factor-two overlap proof protects both old and new funded weighted populations; old raw low bounds prior to a chosen cutoff are not the actual L.

The S₃ branch uses the a=39 all-rank Jordan-pair lift, not any additional involution marking assumption. It masks only t+y=2 with s−rr≥10 and s+5≤26, counting the remainder directly or via independent whole-underlying σ count. Its exact residual has bit length4680. Given the independently verified normal residual bit upper 4717, sum the corresponding integer powers and exact S₃ count using the main reserve:
  2Z[(1<<4441)+(1<<4717)+(1<<4284)+S] < Y.
The exact allocation uses the previously verified sharing argument, not a sum of separate strict comparisons. In particular no new target uses rank27, the no-split C₄ requirements are preserved, and the unused cyclic target remains. The conservative residual ratio times 10^24 has floor 166802219318930016590274.

The normal source is staged in two byte-exact pieces. Concatenate part1 then part2 to normal-residual.py before checking its manifest.

Replay with
  python3 six-receiver.py /path/to/pinned-uniform-low/control.py /path/to/a39/normal-residual.py
  python3 power-audit.py normal-residual.py
  python3 power-audit.py s3-residual.py
with the normal and S₃ source and the prior dependencies pinned by SHA. No remote actions are part of this proof.

### Exact receipts
The final normal replay checked 99,580,903 integer powers; S₃ checked 103,135,846; weighted receiver checked 6,458,920. The exact normal ratio floor(10^12·N·Z/Y) is 93828190478, while the conservative joined test uses the weaker 2^4717 normal upper. Both the normal quartile and strict joint check pass. Exact output and checksums accompany this proof.
