# Polynomial range versus rank variance, and an explicit global range cutoff

**Status.** Written quantitative extraction/adaptation of the existing qualitative Aires–Kahn and Aires–Chan–Pak–Panova arguments, with exact local arithmetic checks. This is not a proof of the 1/3–2/3 conjecture. The constants below are intentionally very generous. The primary inputs are the monotonicity theorem of Graham–Yao–Yao, Stanley rank log-concavity, Shepp XYZ, and the log-concave order-polytope and ideal inequalities used in the cited papers.

## 1. Explicit polynomial range-variance relation

For finite P let sigma(P) be the maximum standard deviation of the rank of any element in a uniform linear extension, and pi(P) the maximum incomparability degree. Set S=sigma(P) and choose an integer k>=max(8,64(S+1)). Define the following integers:

    B=8k, K=16(B+1)^2,
    L=ceil(log2(64k)), D=3k(L+1),
    C=10^7 K D, T=100 K D, eta=1/(100K),
    L2=ceil(log2(300000k)),
    H=C(2+100 K L2), J=16000 k H+1.

Then

    pi(P) < 4 J^2,
    J < 10^21 k^6 L L2.

In particular, on taking k=ceil(64(S+1)), this is a polynomial-logarithmic bound pi(P)=O((1+S)^12 log^4(2+S)), with an absolute (large) constant. The proof quantifies the slope argument of Aires–Kahn (arXiv:2510.26134v1, Sections 3–4), rather than claiming an independent qualitative theorem. Integer cutoffs and the simpler log-concavity moment estimates below avoid unspecified asymptotic constants.

### Rank atoms

If a finite integer-valued log-concave law has no internal zeros, mode j and mode mass p, put s=ceil(2/p)<=3/p. At distance s in either direction the mass is at most p/2; otherwise all intervening s+1 terms have mass at least p/2 and the normalization is exceeded. Log-concavity then bounds all terms at distances ks,...,(k+1)s-1 from the mode by p*2^(-k). Summing the geometric blocks on both sides gives

    E[(X-j)^2] <= 2 p s^3 sum_{a>=0}(a+1)^2/2^a
               = 24 p s^3 <= 648/p^2.

If p>1/k, then s<=3k, and at distance larger than D=3k(L+1) the total tail probability is at most 2 s p 2^(-L)<=6/(64k)<1/(4k). Also |E X-j| <= sqrt(648) k <26k<=D. Stanley gives this log-concavity for linear-extension ranks; support is contiguous since adjacent legal swaps connect all linear extensions.

Conversely if p<=1/k with k>=8, the interval of radius k/8 about the mean includes at most k/4+1 integers, so has probability at most 1/4+1/k<1/2. The variance is at least k^2/128. We will only need this coarse lower bound.

### A two-chain anti-concentration estimate

Use the unidirectional two-chain setting of Aires–Kahn: X=(x1<...<xm), Y=(y1<...<yn), all cross comparisons from X to Y, none from Y to X. Set g_i=#Y before x_i and Psi_(i,j)={g_i=j}. GYY monotonicity (Aires–Kahn Thm 4.1) states that adding consistent X-before-Y constraints increases every X-before-Y probability. Two useful consequences:

* Pr(Psi_(i,j)) <= i/(i+j) for i>=1. Condition on the cut placing exactly the first i X and j Y before the remainder, then the event is that the last in this prefix is x_i. Removing cross constraints maximizes that probability and gives the stated binomial ratio. In particular it is <epsilon if i<epsilon j. For two disjoint chains of lengths m,n, if m+1<epsilon n, every rank atom of an X element is <epsilon, by this inequality or its dual with m-i+1 and n-j.
* If j,n-j>K and (n-j)/(m-i) < (1+1/K) j/i (m-i>0), then Pr(Psi_(i,j))<1/(2k). This is an explicit version of their Lemma 4.4. Condition on x_i<y_(j+1), then the event is y_j<x_i; dropping every other cross relation increases it by GYY. In that model the ratio of the atoms at l-1 and l for l<=j is

    [1+(m-i)/(n-l+1)]/[1+(i-1)/l].

For j-B+1<=l<=j, this is at least

    [(j-B)/j]*[(n-j)/(n-j+B+1)]/(1+1/K)
      >= 1-(2B+2)/K >= 1-1/[8(B+1)].

For the first bound use the hypothesis on m-i, and note (1+a)/(1+b)>=min(1,a/b); using i instead of i-1 only weakens it. The next bound follows by (1-u)(1-v)(1-w)>=1-u-v-w for u,v,w in [0,1], and j,n-j>K. All of the B nearby atoms are at least 7/8 of the atom at j by Bernoulli's inequality. The total probability forces that atom <=8/(7B)=1/(7k)<1/(2k). No limiting constant is hidden.

### Explicit rectangle lemma

Call A,B incomparable sets if every element of A is incomparable with every element of B. In a unidirectional two-chain poset suppose nonempty A subset X and B subset Y satisfy |A||B|>=1/8 of the maximum such product, |B|>=|A|/8, and |B|>=J. We show at least half of A has rank mode mass <=1/k.

Let M be the suffix length from min(A) in X and N be the index of max(B) in Y. The entire X suffix of length M and Y prefix of length N are mutually incomparable across chains. Maximal-product comparison implies |A|>=M/8, |B|>=N/8, N>=M/64. Put l=max(0,m-40M). If l>0 then x_l<y_floor(N/4), because otherwise the incomparable suffix of length 40M and Y prefix of length floor(N/4) has product greater than 8MN (N>=J>20), contradicting near-maximality. If l=0 use a fixed sentinel x0 before everything with g_0=0.

First suppose N>=1000 k M. For x_i in A and j<=N/2, condition on g_(m-M)=j' and the number i' of X before y_N. If the atom at j is possible, j'<=j and i'>=i; the segment between these boundaries is a free shuffle of at most M X and at least N/2-1 Y, so every X atom is <1/k by the first consequence above (m'+1<n'/k). If j>N/2, condition on g_l=j'<=N/4. The remaining segment is unidirectional, i-l<=40M and j-j'>N/4, hence i-l<(j-j')/k; the same atom bound applies. Thus all A is low-atom in this case.

Now suppose N<1000kM. Consider the high-atom indices i in the X suffix of length M, and choose a maximal increasing sublist with gaps at least C, by greedily taking the smallest remaining index. Write these i1,...,it and choose a mode j_r for each. Each g_i lies within D of its mode with probability >1-1/(4k); its mean differs by at most D.

We establish three slope bounds for r_r=(j_(r+1)-j_r)/(i_(r+1)-i_r), when such slopes exist.

**Positive lower slope.** Put a=i_r,b=i_(r+1), gap b-a>=C. If j_(r+1)>=N/2, condition on g_b=j' within D of j_(r+1) and g_l=j0<=N/4. Conditional on the two boundary X placements the intervening segment is unidirectional. GYY and the mean of a free shuffle bound

    E[j'-g_a | boundaries] >= (j'-j0)(b-a)/(b-l)
                              >= N(b-a)/(8*40M)
                              >= (b-a)/20480,

since N>=J>=16D. With probability at least 1/2 the mode-window condition holds, and g_b-g_a is always nonnegative, so the unconditional expected increment is at least (b-a)/40960.

If j_(r+1)<N/2, monotonicity of the means g_a<=g_b and mode-to-mean error imply j_r<=N/2+2D. Condition on g_a=j within D of j_r. Then j<=3N/4 and j<N. Add the feasible comparison x_m<y_N; GYY decreases the remaining expected Y count before x_b. Conditional on it and on g_a=j, the relevant X suffix and Y prefix are a free shuffle. Therefore

    E[g_b-j | g_a=j] >= (b-a)(N-1-j)/(m-a+1)
                       >= (b-a) N/[8(M+1)]
                       >= (b-a)/1024.

The mode-window condition has probability at least 1/2. Both cases give mean increment >=(b-a)/50000. Taking out the two possible D errors and using C>=200000 D gives r_r>=lambda=1/100000. Consequently each difference j_(r+1)-j_r is at least T=lambda*C=100KD.

**Upper slope.** If r_r>=3k, condition on g_a=j within D of j_r. Then j_(r+1)-j >=3k(b-a)-D > 2k(b-a). Apply the first atom estimate to the induced suffix after x_a, so its conditional probability of the claimed mode of g_b is <1/(2k). The excluded event has probability <1/(4k), contradicting original mode mass >1/k. So r_r<3k.

**Strict slope growth.** Suppose r_(r+1)<=(1+eta)r_r. Condition on g_(i_r)=j within D of j_r and g_(i_(r+2))=j' within D of j_(r+2). In the intervening induced poset the middle X has relative index i'=i_(r+1)-i_r, m'-i'=i_(r+2)-i_(r+1)-1, Y mode index j*=j_(r+1)-j and other side n'-j*=j'-j_(r+1). Both Y side lengths are >=T-D>K. Since D/T=eta and both horizontal gaps >=C, the ratio of the two slopes in the anti-concentration hypothesis is at most

    (1+eta)^2/(1-eta) * (1+2/C) < 1+1/K.

The factor 1+2/C accounts for the excluded endpoint X, not just ratio of index gaps. The displayed strict inequality is elementary for eta=1/(100K), C as above, and is included in the exact arithmetic replay. The anti-concentration estimate yields conditional atom <1/(2k). The failure probability of the two mode windows is <1/(2k) by the union bound, giving unconditional atom <1/k, contradiction. Thus r_(r+1)>(1+eta)r_r.

Because (1+eta)^(100K)>=2, the bounds lambda<=r<3k imply t<=2+100K*L2 with 2^L2>=300000k; otherwise enough consecutive factors double the lower slope beyond the upper bound. By greedy maximality at most C indices are covered per chosen point, so the entire suffix has at most H high atoms. The case assumption gives |A|>=M/8 > N/(8000k)>=J/(8000k)>2H. At least half of A has p<=1/k. This completes the rectangle lemma, and the rank-atom lower variance bound gives sum over A of variances >= |A| k^2/256.

### Reduction from arbitrary posets

Choose incomparable A,B maximizing |A||B|, with |B|>=|A|. Then |A||B|>=pi(P), by choosing a singleton and its incomparable set. Let C0 consist of all outside elements below at least one member of A or B, D0 the remaining outside elements. Every comparison across the four parts has lower end in C0 or upper end in D0: a member of D0 below an element of A,B,C0 contradicts its definition, and a member of A below a member of C0 would put that latter member below another member of A (not B) and incomparable to every B by transitivity, contradicting maximality. Symmetric for B.

Condition on the orders induced by a uniform extension on A and B; the conditional law is the uniform extension law after adjoining those order comparisons. No new comparison between A and B can arise because of the cross-part property, which is preserved by adding internal orders. Choose medians a,b of these two chains, passing to the dual (and exchanging C0,D0) if needed so that b precedes a with conditional probability at least 1/2. Fix the induced orders on C0 union A and B union D0 as two total chains. In the resulting conditional poset Q there are no comparisons backwards from the second chain to the first, by the cross-part property. With conditional probability at least 1/2, a and b remain incomparable: every extension with b before a yields such a Q, since reverse comparisons cannot exist in Q. In that event the upper half A' of A starting at a and lower half B' of B ending at b are mutually incomparable, have sizes >=|A|/2 and >=|B|/2, product >=1/4 the original maximum, and |B'|>=|A'|/2. All incomparable products in Q are bounded by the original maximum. These satisfy the 1/8 hypotheses including rounding for even sizes.

If |B|>=2J, the rectangle lemma in every such Q gives sum of conditional variances over A >= |A'| k^2/256 >= |A| k^2/512. The event with probability >=1/2 yields unconditional sum of variances over A >= |A| k^2/1024 by the law of total variance, first conditional on A,B orders then averaged. If k>=64(S+1), this contradicts all variances <=S^2. Hence |B|<2J and pi(P)<4J^2 as claimed. For the coarse bound on J use K<=1296k^2, D<=6kL, C<10^11 k^3L, 2+100K L2<=130000 k^2 L2 and multiply.

## 2. Explicit global threshold for low balance

We now obtain a particular, enormous cutoff for the full conjecture, instead of the previous purely existential range cutoff.

**Width.** Suppose delta(P)<=1/3. In the order-polytope argument of Aires–Chan–Pak–Panova (arXiv:2609.30888v2, Sections 5–6), use tau=1/40, so e^-1-tau>1/3 (e<11/4 suffices). Their Proposition 6.1, based on rank-window and Grunbaum estimates, gives delta>=e^-1-2 sqrt(3) g/w, where g is maximum height gap (adjoin minimum and maximum without changing balance or width). If w>10^15 then g>5*10^12; otherwise Proposition 6.1 already contradicts the assumed balance. Under delta<=e^-1-tau, their Lemmas 6.5–6.7 apply with this numerical tau as follows: height distances >=tau/sqrt(3), variance of normalized coordinate difference <=g*height-distance/tau^2, and the union bound for adding comparisons at distance at least ell=288 tau^-2 g log^2 g yields failure probability <=10e(1+sqrt(3))tau^-3 g^-5. For g>5*10^12 this is <tau^2/(tau^2+4). The Cauchy–Schwarz conditioning estimate then preserves at least half of the height gap, exactly as in Lemma 6.4. Haqi–Kahn's ideal inequality gives a canopy antichain of size >=g/4 and height span <=ell. Their Proposition 6.2 gives

    delta >= e^-1 - 18432 sqrt(3) tau^-2 log^2(g)/g.

For g>5*10^12 the loss is <6*10^7 * 31^2/(5*10^12)<1/40, since log^2(g)/g decreases for g>e^2 and log(5*10^12)<31. This contradicts delta<=1/3. The fixed microscopic tau in the paper is not needed for this coarse width cutoff; the above inequalities supply the checks affected by its change. Thus w<=W=10^15.

**Rank mode from no large balance.** If delta<=1/3, for each x partition other elements into D_x={y:Pr(y<x)>=2/3} (an ideal relative to x) and U_x={y:Pr(x<y)>=2/3} (filter). Let A=max(D_x), B=min(U_x), each size <=w. For all a in A, b in B, Pr(a<x<b)>=1/3. Shepp XYZ twice, first condition on a<x then on x<B, gives Pr(A<x<B)>=(1/3)^{|A||B|}; if one set empty, a single XYZ application gives >=(2/3)^w. (Conditioning on each comparison event is passing to a uniform augmented poset.) This is the argument in Aires–Kahn Thm 2.6. Event A<x<B fixes the rank |D_x|+1; hence each mode mass >=3^(-w^2), and the elementary variance bound in Section 1 gives sigma(P)<26*3^(W^2).

Set k=64(26*3^(W^2)+1) <=2^11*3^(W^2). The logarithmic integers L,L2 are both <=3W^2. The polynomial bound above yields

    pi(P)<4*10^42*k^12*L^2*L2^2
          <=4*10^42*2^132*3^(12W^2)*(3W^2)^4
          <3^(13W^2).

The final inequality is highly loose: the factor without 3^(12W^2) is <10^205, whereas 3^(W^2)>10^300 even using just W^2>=1000. Thus every finite poset with delta<=1/3 has incomparability degree below

    D_global = 3^(13*10^30).

In particular, any finite nonchain counterexample to the exact conjecture lives in this explicit bounded-range class. Combined with the earlier finite-state approximation of the balance infimum, this supplies an explicit, though computationally astronomical, parameter for arbitrary-accuracy global search. It does not bound the length of a counterexample independently of its margin from 1/3, nor decide exact equality of the infimum. It does give a particular explicit choice in the main ACPS improvement: for every nonchain, by their Theorem 1.3 in the restricted range and the trivial stronger case delta>1/3 outside it, we have delta > (5-sqrt(5))/10 + 1/[12 (D_global+1)^(3(D_global+1))]. This is a quantitative instantiation of their existing theorem, not an improved numerical rate or a new unconditional proof independent of ACPS.

The same quantitative relation also makes the bounded-width result polynomial up to logarithms: if fixed width w and delta<=1/2-epsilon, the same Shepp two-sided rank-atom argument gives sigma<=26(2epsilon)^(-w^2), so pi<=O_w(epsilon^(-12w^2) log^4(2/epsilon)). Thus 1/2-delta=O_w((log^4(2+pi)/(1+pi))^(1/(12w^2))) as pi grows, with nonoptimized exponent.

## 3. Exact checks and literature scope

The companion quantitative-variance-replay.cjs enumerates 912 literal unidirectional two-chain posets (each chain length <=5); 19,916 atom inequalities, 68,144 conditional mean triple bounds, 17,325 rectangle-conditioned mean bounds, 12,288 log-concavity inequalities, 3,814 mode second-moment bounds, and 3,200 exact cross-multiplied large-scale binomial-ratio inequalities. It checks the scale inequalities for 8 integer k values through 10^12. A separate exact global-cutoff-arithmetic.cjs verifies eight coarse width and range multiplier bounds, including log(10)<7/3 via a truncated rational exponential series. This validates the elementary identities on finite examples and constants, not the full theorem in Lean. The general proof uses GYY, Stanley, Shepp and the cited order-polytope results.

Primary references: [Aires–Kahn, arXiv:2510.26134v1](https://arxiv.org/html/2510.26134v1), especially Thms 2.6, 3.1–3.2, Lemmas 4.3–4.4; [Aires–Chan–Pak–Panova, arXiv:2609.30888v2](https://arxiv.org/html/2609.30888v2), Prop 6.1–6.3 and Lemmas 6.5–6.7. This is an explicit quantification of their approaches, not a priority claim. Hosted searches did not establish whether anyone has already extracted comparable polynomial exponents. Direct Google and full Lean verification remain outstanding.
