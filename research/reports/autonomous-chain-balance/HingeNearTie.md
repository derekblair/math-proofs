# Associated hinge bounds and a 37/36 minimum near-tie window

December 7, 2026. This improves the strict 41/40 first-position near-tie ratio of VarianceFacetOdds.md to 37/36. The key is a distributional hinge estimate exploiting association, rather than the former whole-cap Cauchy–Schwarz bound. The finite-poset 1/3–2/3 conjecture remains open.

## Result

For any finite poset P and distinct minima v,u let f=e(P−v), g=e(P−u), A=e(P+v<u), B=e(P+u<v). Then

    36 g <= 37 f   implies   B < 2 A.

Exchanging labels, any two minima with first-position count ratio between 36/37 and 37/36 form a strictly one-third-balanced pair. In a hypothetical no-balance poset with m minima and n elements, the first-count spacing now implies sum_(j=0)^(m−1) (37/36)^j < n. This increases the previous allowed ratio excess from 2.5% to 2.777…%.

## 1. A smooth hinge inequality for associated caps

Use the exterior order-polytope caps a,b,c=min(a,b) for the successors of v,u as in the preceding reports. Let F=E b,G=E a,M=E c. Denote by mathcal A, mathcal B the exterior-normalized wedge volumes, and normalize all coordinates by F so F=1, g0=G/F, z=M/F, V=Var(b/F). For the remainder of the proof a,b,c refer to these normalized caps, so E b=1 and E a=g0.

Pointwise the wedge volumes are

    mathcal A = E[b²−(b−a)_+²]/2,
    mathcal B = E[a²−(a−b)_+²]/2.

The squared positive-part function f(t)=t_+² is convex with a 2-Lipschitz derivative. Its smoothness and convex tangent inequalities at the anchor b=1 give

    (b−a)_+² <= (1−a)_+² + 2(1−a)_+(b−1) + (b−1)²,
    (a−b)_+² >= (a−1)_+² − 2(a−1)_+(b−1).

Both statements are independently kernel checked on arbitrary signed integers, and extend to rationals and reals by homogeneity and continuity. The first is especially useful because (1−a)_+ is antitone in a, while b is monotone. Association of the caps (from the finite-box correlation injection) thus gives E[(1−a)_+(b−1)]≤0. Put A0=[1−E(1−a)_+²]/2 and D=(a−1)_+. Taking expectations gives

    mathcal A >= A0,
    mathcal B <= g0−A0 + Cov(D,b).

For the second identity use a²−(a−1)_+² = 2a−1+(1−a)_+², valid for both sides of the anchor. More generally the same hinge expansion can be centered at any constant; the mean anchor makes the first mixed moment vanish in the desired direction.

## 2. Log-concavity controls the hinge residual

The cap a has log-concave survival H(t) and H(0)=1, including a constant cap. It is convex-order dominated by an exponential random variable of the same mean g0. A short justification: log H(t)+t/g0 is concave and is zero at t=0, so H(t)−exp(−t/g0) can change sign only from positive to negative. Their integrals are equal since the means are equal. Thus every tail integral of H is no larger than that of the exponential, i.e. E(a−t)_+≤g0 exp(−t/g0). Equal means and the stop-loss comparison imply convex order; the particular lower-hinge square also follows by integrating put-call parity.

For the exponential, integration gives E(1−a)_+²≤1−2g0+2g0²(1−exp(−1/g0)). Hence

    mathcal B <= g0²(1−exp(−1/g0)) + Cov(D,b).

For m=E D, we have Var(D)≤2g0 m−m². Indeed log-concavity and H(0)=1 imply H(t+s)≤H(t)H(s). Integrating over s≥0 yields a tail residual integral at most g0 H(t). A second integration proves E D²≤2g0 E D. Finally,

    m <= E(a−b)_+ + E(b−1)_+
      <= g0−z + sqrt(V)/2,

since E(b−1)=0 and its absolute mean is at most sqrt(V). Cauchy–Schwarz therefore bounds Cov(D,b) by sqrt(V(2g0 m−m²)). This is the new upper bound; it depends on the one-sided residual rather than full Var(a).

## 3. Strict rational contradiction at g0<=37/36

Assume mathcal B≥2 mathcal A. The previous clone second-moment lower bound and upper wedge yield V≤g0−1. They also yield g0≥1. The previous refined lower moment bound

    2 mathcal A >= z(1+(1−z)²/2)

together with mathcal B≤g0 z forces (1−z)²≤2(g0−1). Thus under g0≤37/36,

    V <= 1/36,   z > z0=76429/100000,
    m <= m0=37/36−z0+1/12=312139/900000.

The expression 2g0 m−m² is increasing in g0 and in m on this range (0≤m≤m0<1≤g0), so exact rational comparison gives

    sqrt(V(2g0 m−m²)) < 12831/100000.

The function g0²(1−exp(−1/g0)) is increasing: its derivative is exp(−1/g0)[2g0(exp(1/g0)−1)−1]>0. At g0=37/36, the alternating Taylor series of exp(−36/37) truncated at degree nine is a lower bound and is strictly greater than 37795/100000 (exact integer factorial/power comparison). Consequently

    mathcal B < (37/36)²(1−37795/100000)+12831/100000
              < z0(1+(1−z0)²/2)
              <= 2 mathcal A.

The middle exact rational inequality has margin about 0.00012336, and the last uses monotonicity of z(1+(1−z)²/2) on [0,1], previously verified. Contradiction. The uniform one-sided claim follows because the normalized g0 is the ratio g/f, with both wedge volumes carrying the same positive normalizing factor. For g0<1 the assumed skew was already impossible by the clone bound.

## Verification

HingeNearTie.lean kernel-checks both universal pointwise hinge inequalities (standard axioms only), and the rational z,m,covariance, Taylor and final strict comparisons axiom-free. No sorry or native_decide. The survival/log-concavity and probabilistic integration arguments are written, not end-to-end Lean.

hinge-near-tie-replay.cjs checks 59,582 literal signed integer hinge inequalities and 3,000 finite exterior/order instances by exact subset DP, 3,356 qualifying one-sided comparisons, including 2 beyond the earlier 41/40 limit. A concrete boundary instance on 11 labels with predecessor masks [0,0,0,3,1,2,11,0,34,17,80] has f=23310, g=22680, A=28490, B=27720; the ratio f/g=37/36 exactly. Its symmetric claim now qualifies. Every exact rational check passes. Independent interactive Neon review was attempted on the public associated-variable problem only, with no private proof files supplied; The exact Neon XHigh authenticated TUI reasoned for over 3m37s and was safely interrupted without a final response, so no completed peer review is claimed.

The result builds on the order-polytope/box approach and clone inequalities in VarianceFacetOdds.md and CapDeficit.md, and on classical log-concavity and association (Chan–Pak correlation survey https://www.math.ucla.edu/~pak/papers/Correlation17.pdf). No priority claim or full-conjecture resolution.
