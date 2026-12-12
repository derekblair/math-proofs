# Exact finite three-survivor capacity at every length

For every finite n≥3, the exact capacity of uniform retention of three distinct positions is attained by an input prior on constants, a balanced one-switch word and a best balanced-tailed two-switch word, together with their symmetry images. In this statement "best" is the explicit one-dimensional scalar minimum over center lengths described below. This closes the earlier n=36-to-eventual-onset gap for the exact capacity formula, without claiming that the nearest-third center always minimizes at finite n≥36. That simpler explicit center is established separately through n≤35 and for all sufficiently large n. Written analytic reduction plus exact finite BigInt certificates; no Lean, priority claim or general iid deletion theorem.

A length-n binary word is sampled at three distinct uniform positions, read in order. Let R_n be the least ratio H/S on nonconstant one-switch rows and L_n the least ratio (H−R_n S)/M on two-switch rows, with S the probability of a nonconstant output and M the probability of 010 or 101. In this note use natural-log units in analytic formulas. The candidate reference probabilities are Q=(a,b,c,b,b,c,b,a) with x=b/a=e^{−R_n}, y=c/b=e^{−L_n}, a=(2+4x+2xy)^{-1}. The capacity in bits, if the dual and attaining prior below are verified, is log₂(2+4x+2xy).

For n=3 the channel is identity on eight outputs. The standalone replay includes the exact shift-free digital-line hull certificate at n=4…35. In that range the witnesses are the balanced one-switch and a nearest-third center with balanced tails, except that n=4 and 5 use the two-switch run lengths (1,2,1) and (1,3,1), respectively. In particular C_{4,3}=log₂(9/2); at n=5, writing R_b=(10log₂10−6log₂6−3log₂3)/9, C_{5,3}=log₂(2+(9/2)2^(−R_b)). The basic fixed-duty digital-line moment and hull proof is included in Appendix A. The all-length proof below establishes that R_n comes from the balanced one-switch for n≥36, and Appendix B gives the balanced-wings reduction of L_n. Thus L_n is an exact minimum over n−2 possible center lengths, not over all binary words. To compare any two candidates exactly, expand every entropy from integer output counts as a rational linear combination of logarithms of positive integers, clear the positive rational denominators, and compare the resulting positive integer products on the two sides. The number of candidates is linear in n; no bit-complexity bound for these exact product comparisons is asserted.

The fixed-output-count auxiliary channel is standard; see [Fertonani–Duman](https://arxiv.org/abs/0810.0785), [Dalai](https://arxiv.org/abs/1004.0400), and the later numerical comparison [arXiv:2604.05867](https://arxiv.org/abs/2604.05867). The present result is for exactly three survivors at every input length. It does not determine the capacity of the ordinary binary channel with independent deletions, and no historical priority assertion is made.

## 1. Uniform refs and basic decomposition

Let t=1/n and q=j/n, l=n−j. The count law is hypergeometric:
```
p_count = ((1−q)(1−q−t)(1−q−2t), 3q(1−q)(1−q−t),
           3q(1−q)(q−t), q(q−t)(q−2t))/((1−t)(1−2t)).
```
Write α=p_1, β=p_2, S=α+β. On every actual Hamming duty, B=H_count−R_n S≥0 by definition of R_n and the existence of a one-switch word whose output is determined by count. When both mixed types have positive mass, let m_1=P(010 | exactly one one), m_0=P(101 | exactly two ones). Let A be the chance that a uniform zero precedes a uniform one, and d=|1−2A|. Without replacement the endpoint imbalance of each normalized conditional law is exactly d: for a one with z preceding zeros, the difference of left and right positional probabilities is [choose(z,2)−choose(l−z,2)]/choose(l,2)=2z/l−1, then average over the selected one; swap colors for the other. Thus J(m,d)=H((1−m+d)/2,m,(1−m−d)/2)−L_n m and
```
Φ=H−R_n S−L_n M = B+α J(m_1,d)+β J(m_0,d).
```
At a zero-weight conditional type omit its term. The required dual inequality is Φ≥0.

For every n≥36, R_n lies between 2 ln2 and (5/2)ln2, and L_n≤(9/2)ln2. For the latter use the two-switch test witness with center nearest n/3 and balanced tails, irrespective of whether it is minimizing. The six combinations of n parity and residue mod3 make R(t),L_test(t) analytic and strictly decreasing over 0≤t≤1/36, by exact one-variable derivative interval certificates. Values, derivatives and upper/lower enclosures for these six analytic continuations are evaluated directly from the exact block counts given in [EventualTemplate.md](../deletion-three-survivor-eventual-template/EventualTemplate.md). In particular the exact R_n is one of the two R(t) curves and true L_n≤ its corresponding L_test(t). The verifier can safely use a common upper R,L_test on a t interval, obtained by evaluating the curves at the left endpoint. It may also cap by separately certified uniform upper bounds.

## 2. Safe regions with no moment relaxation

Small duty: by complement take q≤1/10, so l≥32. A conditional single-one law is a mixture of the laws for an integer number z of preceding zeros. For a constant z-component its entropy/middle ratio is exactly the coalesced two-retention ratio at length l, minimized at balanced z; at m=0 the inequality H≥2.8m bits is trivial. The balanced conditional m lies in [1/2,16/31] with d≤1/32, and the standard inequality h₂(u)≥4u(1−u) gives
```
H >= 4m(1−m)+(1−m)−d²/(1−m)
  >= 45/31−31/15360 > (14/5)(16/31).
```
By concavity of entropy, the same entropy bound (H≥(14/5)m_1) holds after mixing. Thus J_1≥−(22/25)ln2, using L_n≤4.5 bits and m_1≤16/31. For the other mixed type, J_0≥−L_n m_0 and
```
β m_0/S ≤ q/[2(1−2t)]
```
from the maximum hypergeometric central probability j/[2(j−1)]; when j=1 the β contribution is zero. Writing r=β/S=(q−t)/(1−2t), count entropy H_count≥h(S)+S h(r) by the chain rule (h is binary entropy in nats). Therefore
```
Φ/S ≥ h(S)/S+h(r)−R_n−(22/25)(1−r)ln2−(9/2)ln2 * q/[2(1−2t)].
```
On q≤1/20 drop h(r), use 1−r≤1, R_n≤(5/2)ln2, S≤3/20, h(S)/S decreasing, and q/[2(1−2t)]≤9/340. The remaining positive constant is checked by an exact log interval. On [1/20,1/10] the verifier checks positivity on the entire (q,t) rectangle with a 175-leaf outward interval certificate using the exact balanced R curves. This also proves strict positivity for every nonconstant row in the small-duty range.

For q>.1, actual j,l≥2. A second safe region is m_1,m_0<1/32: H(position)≥h(m), and h(m)/m ≥ −ln m+(1−m) > (9/2)ln2 for 0<m≤1/16. Thus both J nonnegative. The third safe region (and its swapped version) is
```
d<2/5,  m_1>1/4,  m_0<1/20.
```
One has L_n>ln2 (in fact ≥2 ln2 below), so J(m,d) strictly decreases for m≥1/4 by J_m=ln(sqrt((1−m)^2−d²)/(2m))−L_n. For m≤1/20,d≤2/5, integrating this derivative from m=0 gives
```
[J(m,d)−J(0,d)]/m ≥ ln(10)+1+0.5 ln(297/400)−(9/2)ln2 > 0.
```
The bound holds because the sqrt expression decreases with m,d and the average of −ln(2m) from zero to m is −ln(2m)+1. The last sign is equivalent to e²>2048/297, certified by partial sum e²>7. At m=0 use continuity.

Given the mean of the integer levels z_i (# zeros preceding each of the j ones), let k be its floor and s its fractional part. Since (z_i−k)(z_i−k−1)≥0, the mixture of the two actual constant-level words z_i=k or k+1 with weights 1−s,s has the same mean A, smaller or equal second moment, thus larger or equal m_1, and m_0=0. In the safe region this mixture has no larger residual by the two J comparisons just proved (the endpoint imbalance d is fixed). Its own residual is nonnegative by concavity of entropy and the definitions of R_n and L_n: each constant-level word is short, including one-switch degeneracies. For swapped orientation exchange the colors. It is crucial that this argument applies to actual finite integer-profile rows; fake fractional tails generally violate the tight finite reference.

## 3. Remaining faces of the exact finite relaxation

For actual duties q∈[.1,.5] use complementation for q>.5, and put x_i=z_i/l. Then
```
m_1 = (2l/(l−1))[A(1−A)−Var_i(x_i)],
m_0 = (4/(j−1)) E_i[(i−(j+1)/2) x_i].
```
Use Var(i)=(j²−1)/12 and Cauchy–Schwarz to obtain a necessary inequality, and exchange colors for its pair:
```
((1−q−t)/(1−q)) m_1 + [3(q−t)/(2(q+t))] m_0² ≤ (1−d²)/2,
((q−t)/q) m_0 + [3(1−q−t)/(2(1−q+t))] m_1² ≤ (1−d²)/2.
```
Also 0≤m_i≤1−d. Fix actual t,q,d and define its compact convex outer set D in (m_1,m_0) by these inequalities. The full residual with the true L_n is concave in (m_1,m_0) on D. Automated box estimates can use the smaller residual obtained by replacing L_n with L_test, but the exact local boundary estimates below use the true L_n. We do not require it to be nonnegative inside the two open local patches: fake rows there can have negative residual. Instead cut each coordinate at 1/32, 1/20, and 1/4. A point exactly at any cut is tested on that cut's face unless it is already in a strict open patch. Otherwise, for a point outside both open patches take the closure of its rectangle of adjacent cut values and intersect D. The entire resulting convex section is outside the strict local patches: the predicates in the open cell are constant in m, and closure at a cut can turn a strict predicate into an equality but not create a new strict predicate. (At fixed d, conditions on d are already constant.) Hence a concave function is bounded below on the section if bounded below on its boundary. Every such boundary lies on one of
```
m_i=0,  m_i=1−d,  m_i=1/32, 1/20, 1/4,
or one of the two displayed parabolic inequalities with equality.
```
Conversely it is enough to check all these faces outside the open patches, even if some face points are not attainable. This is twelve face types with one free m coordinate rather than an enumeration of finite n.

There is a useful safe artificial boundary exception at m_0=1/20, d≤2/5, m_1≥1/4. To prove it for arbitrary feasible relaxed rows, not just actual integer paths, fix the desired A and form the adjacent-integer constant mixture as in Section 2. Its variance in x=z/l is at most 1/(4l²), so its corresponding ((l−1)/l)m_1 is at least K−1/(2l²), with K=(1−d²)/2. Meanwhile the Cauchy inequality on this face gives ((l−1)/l)m_1≤K−[3(j−1)/(2(j+1))]/400. For actual q,t here j≥4,l≥18, so the latter deficit is at least .9/400>1/(2l²). Thus the adjusted first m increases and the second drops from 1/20 to 0, both improving the residual by the same J inequalities, and the short mixture proves this boundary case nonnegative.

There is a general adjacent-integer comparison that accelerates the exact face proof. For high component (m_h=m_1≥1/4) and low component (m_ell=m_0>0), let (c_l=(l−1)/l), (a_j=3(j−1)/(2(j+1))), and define
```
Δ=(a_j m_l²−1/(2l²))/c_l.
```
If Δ>0, the Cauchy relaxation already forces the actual adjacent-integer mixture's high component to exceed m_h by at least Δ. That mixture has low component zero. Concavity and the derivative formula for J then give a lower bound on the normalized difference of residual from the mixture (divide by α):
```
Δ [L_n−log((1−m_h)/(2m_h))]
  + (β/α)m_l[1−log(2m_l)+0.5 log((1−m_l)²−d²)−L_n].
```
The first derivative comparison uses m_h≥1/4 and L_n≥2 ln2 so its multiplying slope is positive; the second is the integral lower bound from Section 2. If the squared log argument is not strictly positive, simply do not use this comparison. The code lower bounds Δ and the low entropic term, upper bounds the high log rate, and tests the four corners in the rectangle of L_n and (β/α)m_l for the resulting bilinear expression. A strictly positive result certifies the whole face box without evaluating its count entropy. Exchange colors for the other orientation. This applies to relaxed face points at actual finite duties, because the adjacent-integer comparison object is a convex mixture of genuine short inputs at the same duty.

The verifier covers each face by adaptive interval boxes in (t,q,d,free m) over the full real ranges. It derives the fixed m by that face expression, intersects both m intervals with simple necessary upper bounds from geometry, and rejects boxes only if provably empty, fully inside one of the strict local patches, or with a strictly positive residual lower bound. Both m components have priori upper bounds 11/20 (m_1) and 3/4 (m_0), from l≥18 and j≥3.6 over this parameter rectangle; the free variables include those bounds. Where a parabolic face gives negative m, clip to nonnegative; if no overlap discard. Probability feasibility in a candidate interval requires m+d≤1. To bound J on a clipped m,d rectangle, evaluate directed entropy on all corners and intersections with that diagonal: these are all vertices, and J is concave in (m,d). Using the endpoint upper reference L_test gives a rigorous conditional lower bound for actual Φ. In this step the implementation normalizes by S>0 and combines the two conditional lower bounds evaluated at the appropriate end of r=β/S=(q−t)/(1−2t); hence the exact cancellation α/S+β/S=1 is preserved. H_count−R_n S is bounded below by the max of 0 and the direct interval bound: the 0 bound is used only for **actual finite** duties, for which it was proved in Section 1; we do not assume it for fictitious real Hamming duties. Crucially it is constant in m for each such fixed q,t,d. Thus no unjustified gradient from fictitious count laws is used. A tighter analytic bound used in the implementation is obtained from exact interval verification that R_qq≥11/2+70(1/2−q)² nats on the whole rectangle. With δ=1/2−q and the actual balanced grid offset δ_bal≤t/2, integration twice from the symmetric midpoint proves

B≥S[(11/4)(δ²−t²/4)+(35/6)(δ⁴−t⁴/16)].

Here each actual q≤1/2 is no greater than its balanced grid representative, so integration covers precisely the needed interval. In hard boxes the verifier can also use the two-dimensional mean-value bound for H_count−R(t)S from its exact central value and interval gradients in t and q, including both parity curves. Each alternative is a rigorous lower bound; taking their maximum is safe.

## 4. Analytic attainment from a minimizing two-switch word

For each center length the wings may be chosen balanced. A minimizer has center duty q>1/10 by the strict small-duty result; complement plus symmetry excludes q≥9/10 as well, and the following sharper argument gives q<2/3. For l≥8, the balanced conditional H_pos/m≥2 bits: m∈[1/2,4/7], d≤1/8, so use the same polynomial lower bound as in Section 2. For l=2..7 we have j≥29 and β/α=(j−1)/(l−1)≥28/6, while h₂(k/l)/m≥2(l−1)/l≥1. The formula
```
L_n = [H_count−R_n S]/(α m) + H_pos/m + (β/α) h(k/l)/m
```
for the selected center proves L_n≥2 ln2 in all cases. If q≥2/3 (j≥2l) and l≥8, the last term alone is >2·(7/4)ln2 and with H_pos/m≥2 ln2 implies >4.5 bits. If l≤7 it is ≥28/6 ln2>4.5 bits. Both contradict the test upper bound. This proves .1<q<2/3.

For the minimizing row (S₂,M₂), M₂=α m≥11/108: use q(1−q)²≥2/27 on [.1,2/3], 1−q−t≥(11/12)(1−q), and m≥1/2. Also M₂/S₂≥(11/36)/2=11/72. Let S₁≥3/4 be the mixed mass of the balanced monotone witness. Make the input prior uniform within each support orbit, with w₂=2c/M₂, w₁=(4b+2c−w₂ S₂)/S₁, w₀=1−w₁−w₂. Their output is exactly Q by symmetry and the matching mixed and central masses. Since x=e^{−R_n}≤1/4, y=e^{−L_n}≤1/4, positivity of w₁ follows from M₂/S₂>1/9≥y/(2+y). Direct algebra gives
```
w₀/a = 2−4x(1/S₁−1)−2xy [S₁−S₂+M₂(1−S₁)]/(M₂ S₁)
     ≥ 2−1/3−(1/8)(108/11+1/3)>0.
```
The latter bound treats a negative bracket as helping. Also w₂>0. Every supported row ties by definition. Therefore once all finite residuals are nonnegative, average divergence gives both the upper bound and its attained exact value.

## 5. Exact arithmetic and replay

The fixed-point interval primitives, including normalization, signed floor and ceiling, and +200 Taylor enclosure at scale 2^48, are the same as in [MonotoneEffective.md](../deletion-three-survivor-effective-monotone/MonotoneEffective.md). Probability jets enclosed in reference derivative checks use first-order quotient and product differentiation; H' = −Σ p_i' ln p_i, since probabilities sum to one. Each face division has a strictly positive denominator on [0,1/36]×[.1,.5]; no unverified zero sign is accepted. For entropy over an interval, the minimum is at an endpoint by concavity; the code bounds the maximum by the endpoint max except when the interval meets [1/3,3/8] containing e^−1, where it uses 3/8. Thus both needed endpoints are conservative. A split creates two closed children sharing the exact scaled midpoint, so coverage is exhaustive; hard caps turn stalled search into failure. Run the single standalone `node all-n-replay.js` (Node 18+). It first verifies all finite lengths n=4…35 and basic arithmetic controls from the two-retention proof. Then its n≥36 section runs the auxiliary and face certificates. It first verifies the uniform references, small-duty entropy bound, strengthened count curvature and monotonicity of both reference curves, then exhausts the twelve exact face checks in the order of the six displayed face types and two orientations. The per-face node counts are [273, 3637, 2125, 1397, 181, 465, 155, 229, 1275, 2825, 110223, 172063], totaling 294,848. Every face has zero unverified boxes; maximum depths are no greater than 25. Each face has a 300,000-node and 65-depth hard cap. The interval verifier enumerates a compact real parameter cover, not finite word families or a sequence of n. No source files or lookups beyond this script are needed to replay the finite certificates. The all-length proof of R_n comes from the proved curvature guard and the endpoint argument in Appendix B.

## Appendix A. How the n=4…35 certificate covers every binary word

### Fixed-duty row hull

Fix j ones and l=n−j zeros. For i=1,…,j let z_i count preceding zeros before the i-th one. Every nondecreasing list of integers 0≤z_i≤l corresponds to a word. Set A₀=Σz_i, B₀=Σz_i², C₀=Σi z_i. The integer counts of patterns, in order 000,001,010,011,100,101,110,111, are
```
choose(l,3);
(B₀−A₀)/2;
l A₀−B₀;
j A₀−C₀;
[B₀+(1−2l)A₀+j l(l−1)]/2;
2C₀−(j+1)A₀;
l choose(j,2)−C₀+A₀;
choose(j,3).
```
For outcomes with one one, count choices of two zeros before/after the one. For 011 sum (j−i)z_i over the first chosen one i; for 110 sum (i−1)(l−z_i) over the last chosen one. For 101 sum z_k−z_i for i<k. These prove all formulas by elementary counting.

Every linear objective on the rows at fixed j,l is a constant plus Σ[(α+γ i)z_i+βz_i²]. If β≥0, write z as the mean of the l step vectors whose ith components are l·1[z_i≥k] for k=1,…,l, then apply convexity (the l=0 case is trivial). If β<0, complete the square, minimizing squared distance to an arithmetic progression r_i. For nonnegative slope use componentwise nearest integers clipped to [0,l]; the monotonicity of rounding preserves validity. For a decreasing r_i, the reverse rearrangement inequality gives Σz_i r_i≤(Σz_i)(Σr_i)/j, since the pairwise products (z_i−z_k)(r_i−r_k) are nonpositive. The mean objective of all constant vectors z_i (with one constant chosen for the whole vector) then beats the given vector in supremum, so one constant is optimal. Points on rounding boundaries are limits of generic slopes/intercepts; a convergent sequence of optimal profiles has a constant subsequence because the number of possible profiles at fixed n is finite, and its limit still maximizes the continuous linear objective. Thus the fixed-duty row convex hull is exactly generated by jumps, constants, and clipped rounded increasing arithmetic progressions that cross no half-integer threshold. Trivial whole-word constants fill j=0 or l=0.

For exact polynomial enumeration, put crossing lines intercept+i·slope=k+1/2 for 1≤i≤j and 0≤k<l in the half-plane slope>0. Their positive pairwise intersection slopes are deduplicated rational numbers with numerator in [1,l−1] and denominator in [1,j−1]. Use a rational point in each open slope interval between consecutive crossings (also before first and after last), sort all jl intercepts at that slope, and take a rational sample in each open intercept interval. The signs of all threshold inequalities remain the same throughout each such cell. This yields O((jl)²) candidate profiles per duty and O(n⁵) across duties (row generation may use an extra O(n) time factor). This is an exact row-hull compression, not a closed-form capacity calculation for all n: any prior on the original rows can be replaced by a prior on their hull generators with the same output marginal and at least as much information by concavity of conditional entropy.


At each replayed length the exact R,L are calculated from the displayed two short witness rows using directed integer-scaled log intervals. The residual H−RS−LM is concave in the row, so validating every point in the hull-generating family proves the upper bound, and exact prior feasibility uses matching of the same three masses as Section 4. In that small range the script verifies R≥1 and L≥1 in bits, S₂≤3 M₂ and the exact integer lower bound for w₀. Specifically with integer counts S_A,S_B,M_B and N=choose(n,3), the positive guard is 4 S_A M_B−4 M_B(N−S_A)−max(0,N(S_A−S_B)+M_B(N−S_A))>0, derived by multiplying the w₀/a bound by 2 S_A M_B with x,y≤1/2. An unresolved nonzero residual is a hard failure; equalities are recognized by exact prime factor exponent cancellation. The standalone source also checks that both witness rows match literal triple enumeration at every small length and validates 192 independent signed linear support computations on 552 literal words. Its exact totals are 875,254 distinct moment profiles, 3,230,330 raw profile visits and 18,483 rational slopes.

## Appendix B. Exact choice of the one-switch and two-switch search spaces

**One-switch.** For n≥36, on q∈[1/10,1/2], the strict count-curvature certificate together with symmetry R_q(t,1/2)=0 shows that R(t,q) decreases strictly toward 1/2, so the closest discrete duty is optimal there. For q≤1/10, S≤2/7, H/S≥h₂(2/7)/(2/7)>8/3 bits because h₂(s)/s decreases and 7²¹>2²²·5¹⁵. At the balanced count S≥3/4 (since 4jl≥n(n−1)) and H≤2 bits, so extreme duties cannot be better. Complementation covers the far right. This proves R_n is achieved by the balanced one-switch.

### The two-retention entropy/discord ratio is minimized at balance

Use natural logs during differentiation. Write counts a=n−b≥b (these are NOT the preceding output probabilities a,b). The entropy per cross mass, in nats, can be written
```
G(a)=(1+x+y)ln(1+x+y)−x ln x−y ln y,
x=(a−1)/(2b), y=(b−1)/(2a).
```
For a,b>1 define f(t)=t² ln[n(n−1)/(t(t−1))]. Since x'=(n−1)/(2b²), y'=−(n−1)/(2a²), differentiating shows that G'(a) has the sign of f(a)−f(b). For t>1 both t² ln t and t² ln(t−1) have strictly positive third derivative: they are 2/t and 2[(t−1)²−(t−1)+1]/(t−1)³, respectively. Therefore f'' is decreasing. It follows that g(b)=f(n−b)−f(b) is concave for 2≤b≤n/2, since g''(b)=f''(n−b)−f''(b)≤0. At b=n/2, g=0. At b=2 and n≥8, split the first logarithm into ln[n/(n−2)] + ln[(n−1)/(n−3)], and use ln(1+z)≥z/(1+z) on both terms to get
```
g(2) ≥ 4(n−2)²/n − 8 ln n + 4 ln 2 > 0.
```
The final expression is positive at n=8 (18−20 ln2>0, since e^(3/4)>1+3/4+(3/4)^2/2>2), and its derivative 4(1−4/n²)−8/n is positive for n≥8. Thus g≥0 on the interval, so G is minimized at the most balanced integer a,b with b≥2.

If b=1, s=2/n and H=h₂(s). For n≥8, h₂(2/n)/(2/n)≥h₂(1/4)/(1/4)=log₂(256/27)>3. Here h₂(s)/s decreases by differentiation. For the balanced count, s≥1/2 and H≤h₂(s)+(1−s)≤2−s, so H/s≤3. Thus b=1 cannot improve the minimum. The finite cases n=2…7 compare exactly by positive integer powers: writing U,V,S for the integer binomial counts and N=U+V+S, the quantity to minimize is log₂[N^N/(U^U V^V S^S)]/S, with 0^0=1. The standalone combined replay explicitly checks the required finite n=2…7 power comparisons and boundary signs for n=4…7. No interval numerics enter the proof.


**Balanced wings at each fixed two-switch center.** Up to complementation write a two-switch word as 0^k 1^j 0^(l−k), with 1≤k<l. Let u=k/l and m=2k(l−k)/(l(l−1)). The one-one conditional law is exactly the sorted two-retention distribution over the two wings, viewed as the number of zeros preceding the one; call its entropy H_pos. The other conditional law has no alternating middle mass and entropy h(u). Consequently
```
(H−R_n S)/M = (H_count−R_n S)/(α m) + H_pos/m + (β/α)h(u)/m.
```
The count base is nonnegative and m is largest at balanced k; the second term minimizes at balance by the two-retention comparison just proved. For the last term, use the entropy Taylor series
```
1−h₂((1+x)/2)=Σ_{i≥1} c_i x^(2i), c_i=1/[2i(2i−1)ln 2]>0, Σ_i c_i=1.
```
It proves both h₂(u)≥4u(1−u) and that h₂(u)/(u(1−u)) increases with distance from 1/2: divide the series by 1−x² and its nonconstant coefficients are the positive tails 1−Σ_{i≤k}c_i. Since h(u)/m is a positive constant times that quotient, it too minimizes at balance. This proves the one-dimensional reduction for L_n.
