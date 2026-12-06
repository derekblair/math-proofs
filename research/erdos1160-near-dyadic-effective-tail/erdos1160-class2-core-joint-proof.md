# Normal-Sylow-3, strongly moving, and central-elementary-Frattini-core groups: joint reserve

For every a≥80, the combined number of isomorphism types G of order 3·2^a in the following union is strictly below g(2^(a+2)):
1. G has normal Sylow 3;
2. the action of a Sylow 3 generator σ on N=O₂(G) has |C_N(σ)|≤|N|^(3/4);
3. Φ(N) is elementary abelian and central in N.
The last condition is the usual Frattini class at most two. This remains a partial result; arbitrary higher-Frattini-class weak-action cores are not covered, and no end-to-end Lean verification is claimed.

Reuse the normal-Sylow-3 and moving-core proofs. It suffices to bound the count in (3) whose Sylow 3 action on N is nontrivial, since the trivial action gives a normal Sylow 3. In the normal-Sylow-2 branch N has order 2^a, and in the other branch N has order 2^(a−1) with quotient S3. Write |N|=2^k. The modules V=N/Φ(N), W=Φ(N) have respective linear module types 1^s⊕U^t and 1^x⊕U^y under C3, with U irreducible binary of dimension two. Thus k=s+x+2t+2y. Set c=s+x, β=2(t+y), and note β≥2 for a nontrivial action. Indeed a trivial action on V would force an order-three automorphism of the 2-group fixing V to be identity, by the 2-group kernel on the Frattini quotient.

For fixed modules and actions, N is a central extension of V by W of C3-invariant class in H²(V,W). Conversely each such extension class gives at most one lifted action up to conjugacy, by the 2-group kernel Hom(V,W) and Schur–Zassenhaus. As in the moving-core proof, H²(V,F₂) has multiplicities m₀=s(s+1)/2+t² and m_U=st+t(t+1)/2. The number of ordered equivariant extension classes is at most 2^J with J=x m₀+2y m_U. Do not assume this quotient classifies all pairs: no subtraction for change of bases is needed.

## Uniform cubic and two quadratic bounds

The cubic part of J is x s²/2+x t²+2y s t+y t². It is at most
  F(k,β)=2c³/27+c β²/4+β³/54.
Here x s²/2≤2c³/27, the cross terms are ≤c(t+y)², and y t²≤4(t+y)³/27. The quadratic remainder of J, xs/2+yt, is at most c²/8+β²/16≤k²/8.

For k≥10 the cubic upper is maximized, on 2≤β≤k, at β=2. Indeed normalize by k³ and write z=β/k; differentiating gives (-8+34z−33z²)/36, with a local minimum at 4/11 and local maximum at 2/3. The latter value is 11/243. Because 2/k≤1/5 and the normalized function is decreasing up to 4/11, its value at the left endpoint is at least its value at 1/5, which is strictly greater than 11/243. Write C(k)=F(k,2)=2(k−2)³/27+(k−2)+4/27.

For the normal-Sylow-2 branch this gives at most C(k)+k²/8 bits before counting module types. For the nonnormal-Sylow-2 branch we reuse the exact upper lift from the moving-core S3 presentation: at most s²/2+t²+(s+t)(x+2y)+s+c+6 bits (binary involutions, semilinear involutions, relative lifts, and the square of a quotient transposition lift). Adding this extra quadratic to xs/2+yt gives
  s²/2+(3/2)sx+ t x+2s y +t²+3t y.
The first two terms are at most 9c²/16, the next two at most cβ, and t²+3ty≤9β²/32. The latter follows by writing u=t+y, so t²+3ty=t(3u−2t), maximized at 3u/4. The sum is therefore at most 9c²/16+cβ+9β²/32 =9k²/16−kβ/8−5β²/32≤9k²/16. The additional linear cost s+c+6 is at most 2k+6.

There are at most (k+1)^4 module tuples, costing at most k/2 bits for k≥79. The base case is 80⁸≤2^79; the ratio to the next left side is at most (81/80)⁸<2. Thus at a≥80 the normal and nonnormal branches have respective log-count uppers
  UN=C(a)+a²/8+a/2;
  US=C(a−1)+9(a−1)²/16+5(a−1)/2+6.
Both are at most Q(a+2)−5, where Q(m)=2m³/27−4m²/9. With a=80+u, the respective differences are
  (23/72)u²+(287/6)u+48019/27,
  (5/48)u²+(821/72)u+34583/144.
Both have positive coefficients. Summing branches, the entire nontrivial-action class-two-core count is at most 2^(Q(a+2)−4).

## Allocation in the same reserve, not addition of separate inequalities

Use Y for the no-marker class-two reserve target from erdos1160-normal-c3-moving-joint.md. It has size at least 2^(E(a+2)−1), with E≥Q. The count just established is at most Y/8. The earlier arbitrary-class strongly moving count is at most 2^(Q(a+2)−5)≤Y/16, by the already checked cubic difference ≥2025472/55296>5. The normal-Sylow-3 low demand is at most Y/8, since the finite bit margins in the joint proof are ≥1402 and the tail polynomial also has at least three spare bits beyond its required comparison. Thus the combined low demands are ≤Y/2, and the rank-by-rank high counts have the needed twice-coverage wherever the rank coincides with Y's rank. As in the prior proof, the split-marker injection is disjoint from Y and the other inflated targets, and the cyclic target gives strict inequality. Overlap between the two action-based source categories only makes the sum an overcount.

Replay the exact scalar checks with python3 erdos1160-class2-core-joint-control.py. The other dependencies are the sealed all-gap, earlier reservoir, and moving-core packets; no classified group data are used here.
