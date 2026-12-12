# One-sided triple pin bound and a mixed split-six theorem

Let A={0,1,2} be a designated antichain in an arbitrary finite poset: every distinguishing lower outsider (below at least one A label) omits at most two A labels, and every distinguishing upper outsider is above all A. Others are neutral, with unrestricted consistent relations. Say a label is pinned if it occurs before some lower distinguisher. If A has no strictly balanced internal pair, its ≥2/3 majority order is transitive since every order has positive support; relabel it 0<1<2. Then its last label 2 is pinned with probability **strictly less than 1/3−29β/120**, where β is the probability all three labels follow all lower distinguishers. The proof first gives the simpler strict 1/3 bound. The dual concerns the canonical first upper label. The stronger general 9/44 or 1/6 bound is not claimed.

## General unilateral bound

Use the marked-gap notation and exact standard posterior cuts in balance-unilateral-triple-pin-moment-cone.md: after removing first two slots, G_i their slot-i lower gap, B baseline gap, g_i=G_i−B, and h_ij=min(g_i,g_j). Normalize the common baseline C=E B²/2 to 1 (every expectation on the same positive count scale). Put a=L0,b=L1,t=L2, where L_i=E B g_i, and set (x,y,z,w,v,h)=(D01,D02,D10,D12,D20,D21) for ordered double excursions, D_ij=E[g_i h_ij−h_ij²/2]. Full relative-order weights are W_ij=1+L_i+D_ij. Total Z is their sum, and canonical-last pin mass P=2t+y+w+v+h. We argue if P≥Z/3.

The 02 minority mass is 3+b+P−y, and 12 minority mass 3+a+P−w. Each is at most Z/3, so y≥3+b and w≥3+a. Add canonical 01 and 12 majority rows (write each as 3 times its minority minus Z≤0). This yields
2x≥6−a+2b+5t+y+z+w+v+4h≥12+3b.
Fixed-first rank-one harmonic for competing second labels 1 and 2 gives xy≤(1+a)². Consequently (1+a)²≥(6+3b/2)(3+b)≥(b+4)², and a≥b+3.

Let Q0 be the true synthetic moment E G0²/2, permitting both slots after any type that omits 0. Its first-only and genuine double excursions are separated positive pieces of the synthetic volume (with possible extra ghost regions), hence Q0≥1+a+x+y≥13+7b/2. Let Q12 be the both-slots-only-pair12 treatment, with pure double atom K12=E h12²/2. Thus Q12≥1+K12. The allowed types for Q0 and Q12 are disjoint: no type can omit all three. Rank-two harmonic gives 1/sqrt(Q0)+1/sqrt(Q12)≥1. Put u=√(13+7b/2)≤sqrt(Q0), so u>7/2. Then (u−1)sqrt(Q12)≤u, giving
K12 (u−1)²≤2u−1.

On the other hand pure-pair Cauchy gives w²≤4 A1 K12, where A1=E g1²/2. Marked FKG covariance and log-concave (IFR) survival give E G1²≤2(E G1)², E B²≤2(E B)² and E G1 B≥E G1 E B. Since E G1 B=2+b and E B²=2, this yields E G1²/2≤(2+b)². Thus A1=E G1²/2−(1+b)≤b²+3b+3. Also w≥3+a≥b+6. Combine:
(b+6)² (u−1)²≤4(b²+3b+3)(2u−1).
But after substituting b=(2u²−26)/7, the difference multiplied by 49 is the degree-six polynomial with coefficients [118809/16,33195/4,7855/4,74,119,44,4] in powers of u−7/2. All are strictly positive, a contradiction.

## Actual two-sided consequence

Split six means T=A disjoint union B with three labels each, all lower omissions contained in A and all upper omissions in B; arbitrary neutral poset. Assume one block's own side has **at most one size-two omission type, and its unpaired label is never omitted** (if no size-two type, that block already has a strict internal pair by the one-sided cap-one triple theorem). The other block can have all three two-omission types and arbitrary singleton types. If neither block has a strict internal pair, the exact sole-pair rigidity theorem in balance-unilateral-triple-pin-bound.md says the two-element omitted cohort is the first two labels in the lower orientation or the last two in the upper orientation. Thus the sole-pair block's central boundary label is the unpaired, never-omitted label, with pin probability zero. The other block's central boundary label has pin probability <1/3 by the theorem. Across the split any such cross comparison has signed bias exactly P(either is pinned), since otherwise both are in the exchangeable interior. Hence the cross pair is strict. This genuinely includes conflict-cover budget three: the high block may contribute a triangle and the opposite block one flagged edge. It does not resolve tau=3 generally or split triangle+one pair when the unpaired label itself has a singleton omission.

## Validation boundary

Standalone balance-unilateral-pin-third-replay.py exactly expands the positive polynomial and independently enumerates an actual 67-element mixed split instance with one neutral outsider, conflict graph triangle plus disjoint edge, no strict balanced internal pair in either block, and a strict central cross pair. It checks closure, exact type declarations, and all 15 exact forward counts by labelled ideal DP. It gives 4,026,604,384 total extensions and central oriented probability 506354485/1006651096. The Lean scope is the abstract algebra of the strengthened form below, not the order-polytope/FKG interpretation or the full poset theorem. No priority claim.

## Quantitative deficit: 4C/3, strengthened to 29C/20

To obtain the stronger 4C/3, retain the full pure-pair reverse ((w+K)^2\le4AK), where (A=b^2+3b+3) and (K=K_{12}). If (0\le K\le H\le A), this implies ((w+H)^2\le4AH): first (w\le A), because ((A+K)^2\ge4AK) and (w,K\ge0). The difference of (f(H)-f(K)) for (f(t)=(w+t)^2−4At) is ((H−K)(2w+H+K−4A)\le0). Use (H=(2u−1)/(u−1)^2\le3\le A) for u≥3. Under e≤4/3 the majority bounds give x≥14/3+3b/2, y≥5/3+b and w≥5/3+a. The row-product difference after subtracting (11/4+11b/9)^2 is 31/144+4b/9+b²/162, giving a≥7/4+11b/9, Q0≥109/12+67b/18 and w≥41/12+11b/9. With u²=109/12+67b/18 and v=u−3≥0, the denominator-cleared difference
\[
646416\{[(41/12+11b/9)(u-1)^2+(2u-1)]^2 -4(b^2+3b+3)(2u-1)(u-1)^2\}
\]
has coefficients [70913920,103591808,38079792,−5612488,4627993,11485920,5406288,1020672,69696] in v. On 0≤v≤1 combine quadratic with the negative cubic; on v≥1 its coefficients in v−1 are [229583601,278995500,268349406,275510940,183754153,69260736,14502480,1578240,69696], all positive. Contradiction. Thus p_pin<1/3−2β/9. Applied to the mixed split condition, the allowance for the opposing isolated label is now 2β_high/9. No claim for unrestricted split or general budget three.

Kernel-checked Lean 4.34.1 abstract algebra: balance-unilateral-pin-deficit-four-thirds.lean, a complete certificate with only the standard three axioms. Exact standalone coefficient replay balance-unilateral-pin-deficit-follow-on-replay.py. Order-polytope application remains paper proof.

### Optional sharper 29C/20 variant (exact Bernstein and kernel-checked)

Keeping the enhanced pure-pair reverse, assume e≤29/20. Then x≥91/20+3b/2, y≥31/20+b, w≥31/20+a. The row-product residual after subtracting (53/20+11b/9)^2 is 3/100+143b/360+b²/162, so a≥33/20+11b/9. Therefore Q0≥35/4+67b/18 and w≥16/5+11b/9. Set u²=35/4+67b/18 and v=u−29/10, which is nonnegative and still gives (2u−1)/(u−1)^2≤3. The same enhanced reverse and harmonic algebra imply that
\[
P(v)=28056250000\{[(16/5+11b/9)(u-1)^2+(2u-1)]^2-4(b^2+3b+3)(2u-1)(u-1)^2\}
\]
is nonpositive. Its coefficients in v are [1819419469129,2095985964580,−321764305800,−1317366119000,−293090887500,329595100000,202509500000,41880000000,3025000000]. The minima of its degree-eight Bernstein coefficient arrays on [0,1], [1,2] are 1819419469129 and 17377376333378/7, which are positive. For v≥2 all coefficients in v−2 are positive: [19138642223089,62730898913380,93273905680200,70796830781000,30267830112500,7632829100000,1127629500000,90280000000,3025000000]. Contradiction. This proves p_pin<1/3−29β/120 and the corresponding mixed allowance 29β_high/120. It does not settle arbitrary nonzero singleton pin. The 4/3 variant has the shorter positivity argument.

Exact combined replay balance-unilateral-pin-deficit-follow-on-replay.py checks the Bernstein calculation and each coefficient. Lean 4.34.1 independently kernel-checks all abstract inequalities in balance-unilateral-pin-deficit-twenty-nine-twentieths.lean, theorem UnilateralTriplePin.deficitTwentyNineTwentiethsCertificate (standard three axioms only, no sorry or native_decide).

Background on the unrestricted conjecture and a general bound strictly below 1/3: [Aires, Chan, Pak and Panova (2026)](https://arxiv.org/abs/2609.30888v2). The present results concern designated pairs and the stated split hypotheses only.
