# Erdős #1160: complete finite a=38 join, using variable collision fibers

Let g be the group isomorphism count and use the prior a=37 simultaneous allocation. This packet verifies the strict inequality g(3·2^38)<g(2^40) by exact group-count bounds and exact integer replay. It is not an all-exponent result or a Lean formalization. The new step is a variable fiber bound for the six-tuple receiver and a full underlying-action transfer in the quotient S₃ branch. The degree-64 faithful-core classification is not assumed or used.

## Simultaneous base marks and the target ranks

For nontrivial C₃ action define s,t,x,y as in the prior paper. In the two defect-four cases t+y=2, the actual dyadic bases are C=C_N(σ) in the normal-Sylow-2 case, and P=N_G(⟨σ⟩)/⟨σ⟩ in the quotient-S₃ case. Both have order 2^(a−4)=2^34. Use the exact y=0 and faithful index-sixteen gluing models and the preceding proof of P-action lifting, which did not assume P splits over its subgroup C. At base rank d their joint mark bound per unmarked base is
  M_d=(1+256(2^d−1))D_d,
where
  X=Σ_(u=0..4) Gaussian(4,u)·2^(34u), B=Σ_(u=0..2)2^(34u),
  D_d=(1+3·2^d+2^(2d))X+(3+9·2^d+3·2^(2d))B.
As before s≤d(C)≤s+4. For the S₃ branch s−rr≤d(P)≤s+5, where rr is the rank of the projected transposition minus identity on the s-dimensional fixed part. Every masked bin therefore fits the exact rank allocation if its whole interval is contained in the receiver ranks. The normal code masks conservatively only s=13,…,21, so its possible C ranks are in 13,…,25. The S₃ code masks precisely t+y=2, s−rr≥11, s+5≤25. Base ranks 11,…,25 are admitted by the new receiver. The main clean target rank is exactly 26 and does not overlap.

## Variable kernel collisions across base isotypes

For a base B₀ of rank d and order 2^34 let e=34−d, c=dim ker of inflation from H²(B₀/Φ(B₀),F₂) to H²(B₀,F₂), and z=dim Ω₁Z(B₀)∩Φ(B₀). Here Ω₁Z is the elementary subgroup of central elements killed by squaring. The previous six-tuple count gives at least
  good(d,6,c)/(2^(6c)|GL(d,2)||GL(6,2)|)
relative extension types. This counts extensions after marking their central kernel as a subgroup, but with unmarked quotient isotype and kernel basis forgotten. All target groups have no split C₄ and the same rank d. Let T be one such target H's intrinsic elementary central Frattini subgroup Ω₁Z(H)∩Φ(H), of dimension h. Removing a counted marked kernel K≤T of dimension six gives quotient B₀. The image of T in B₀ is central elementary and in Φ(B₀), because quotient maps carry squares and commutators to squares and commutators. It has dimension h−6, since K⊂T. Thus h≤z(B₀)+6 for **each** marked kernel of this target, even when different kernels give different z. At most Gaussian(h,6) kernels of H can be counted across all quotient isotypes, and a kernel determines its quotient. Assign each counted kernel weight 1/Gaussian(z(B₀)+6,6), bounded above by 1/Gaussian(h,6); their total per H is at most one. Consequently the correct relative-to-absolute lower bound uses *each base's own* denominator Gaussian(z+6,6), without assuming all targets or quotients share the same z. This weighted proof avoids an invalid use of a maximum chosen only within a single base stratum.

At rank d the funded pairs (c,z) satisfy exactly
  good(d,6,c) ≥ 2 M_d · 2^(6c)|GL(d,2)||GL(6,2)|Gaussian(z+6,6).
Thus the full no-split-C₄ target population of rank d pays at least twice the combined normal and S₃ funded demand there. The published old four-tuple control is replayed with factor two over each same rank d=11,…,25. The fixed low bound remains 3888 bits, with its derived-marker splits precisely (rank10,cutoff15) and (rank11,cutoff17). The raw old estimate at rank11 before this cutoff is not its actual remainder; the cutoff is part of the exact replay. At every shared rank the old funded part, and only that part, also has twice its required demand. Taking the larger of these two target lower bounds pays their sum. The unfunded old remainder is charged once to L. The separate main rank26 allocation and strict unused cyclic type are unchanged.

## Exact unfunded (c,z) bound

Let n=d(d+1)/2. The number of bases with given c is at most
  B_c=Gaussian(n,c)·2^[(e−c)(n+min(binomial(c,2),dc))+d·binomial(e−c,2)]
as proven in the preceding central-elementary Frattini quotient argument. Independently, quotient out the intrinsic elementary central T₀=Ω₁Z(B₀)∩Φ(B₀) of dimension z. The quotient has rank d and depth j=e−z. The raw Frattini tower gives at most 2^[j n+d·binomial(j,2)] quotients and H² dimension at most n+dj for each. Central extension by the elementary group T₀ costs at most 2^[z(n+dj)] class labels. Thus the number at given z is at most
  B_z=2^[j n+d·binomial(j,2)+z(n+dj)].
For every unfunded (c,z) charge min(B_c,B_z)·M_d. Sum these terms once across both source branches. There are no unfunded pairs at ranks15,…,25; the high leftovers at ranks11,12,13,14 have respective bit lengths 4024,3577,3110,2449. Combined they have bit length 4024. It is harmless to include impossible pairs or types already retained in an unmasked residual upper.

## Full projected-rank-zero relative transfer

For the remaining quotient-S₃ branch, first count all underlying σ-group isotypes (N,σ) with fixed (s,t,x,y), using the established normal tower upper. This count includes **both** first-fixed and first-moving types; the older S₃ controller reused only its first-fixed part. Here ignore any transposition when selecting the underlying representative or cohomology normalization. A projected transposition τ_V of fixed rank rr=0 is identity on S=V^σ and a semilinear involution on the moving F₄-space of dimension t. There are |GL(t,4)|/|GL(t,2)| such projections: Galois descent gives an F₂ fixed basis which is an F₄ basis, and the stabilizer of a chosen Frobenius is GL(t,2). We pay the whole factor also when t=1.

For each fixed representative (N,σ) and prescribed projected τ_V there are at most 2^[sx+t(x+2y)] conjugation lifts: compare two candidates by a relative automorphism of N commuting with σ and fixing V. Choose s σ-fixed lifts of a basis of S (coprime fixed-point lifting). An image of each lies in a fixed Frattini coset of size 2^x. Choose one lifted generator for each F₄ moving coordinate; its image lies in one full coset of Φ(N), size 2^(x+2y), and the image of its σ-translate is forced. Their projected vectors generate V, hence the chosen lifts generate N. A possible square w of the transposition is in C_N(σ) of size 2^(s+x). Thus multiply the full normal upper by
  |GL(t,4)|/|GL(t,2)| · 2^[sx+t(x+2y)+s+x].
This is an **independent** estimate, not a multiplicative extra saving applied to a bound using τ-dependent markings. Take its minimum with the existing direct S₃ upper in the same rr=0 bin; leave rr>0 untouched. This uses no new transposition center division. Although the old upper includes a valid center-gauge route, the new independent whole-underlying estimate does not rely on further gauge optimizations.

At s=15, the μ=6 (t,y)=(1,2) and (2,1) projected-rank-zero raw bounds fall from 4082 and 4081 bits to 3876 and 3896 respectively. The largest surviving bins are projected-rank-one with μ=6, and the aggregate S₃ residual has 3989 bits. The normal residual has 3938 bits and y=0,1,2 parts 3887,3938,3936. The exact main reserve ratio has floor log₂ 4045. The joint source checks by strict integer arithmetic
  2 Z [(1<<3888)+(1<<3938)+(1<<4024)+S_3] < Y,
with exact residual S_3 and exact clean-reserve numerator/denominator Y,Z. Thus all demands fit simultaneously by the unchanged proved final sharing rule.

Replay the receiver against the pinned uniform-low controller, then both normal and S₃ sources with the prior AST exact-power audit. The packet carries exact receipts and SHA-256 manifest. No remote actions are part of the proof.

### Exact receipts
The joint conservative total has floor(10^12·Z·total/Y)=318159, with strict joint assertion true. The normal execution checked 97,472,460 powers and the complete S₃ execution checked 67,493,743 powers without float or negative exponents. The receiver exactly reports the funded (c,z) census and high leftover bit lengths. Pinned low controller SHA-256: a7c69c51ae424c0f905a2424c70cee2efb726f655056d57782cbb3f72fa66493.
