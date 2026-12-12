# Inverse-hazard cap-gap inequalities and the 207/200 near-tie window

December 7, 2026. This strengthens the 37/36 first-position odds window and supplies two general distributional inequalities not requiring a cap-gap covariance sign assumption. The full finite-poset 1/3–2/3 conjecture remains open.

## Main theorem for minima

For distinct minima v,u of a finite poset P, put f=e(P-v), g=e(P-u), A=e(P+v<u), B=e(P+u<v). Then

    200 g <= 207 f   implies   B < 2 A.

Exchanging the labels, a first-position count ratio between 200/207 and 207/200 forces a strictly one-third-balanced pair. The relative excess over one is now 3.5%, up from 2.777…% in HingeNearTie.md, a 26% increase. A no-balance poset with m minima and n vertices consequently requires strictly spaced first counts with sum_{j=0}^{m-1}(207/200)^j < n. There is no claim this resolves the unrestricted conjecture.

## 1. Cap notation and exact directional gap

Use uniform measure on the exterior order polytope Q=P-{u,v}, with caps a,b the earliest successor coordinates of v,u respectively, and c=min(a,b). A missing successor set has constant cap 1. Write

    F=E b, G=E a, M=E c,
    d=a-c=(a-b)_+, D=E d=G-M,
    e=b-c, U=E[c e], V=Var(b).

The normalized wedge volumes (write mathcal A,mathcal B) are

    mathcal A=E[c²/2+c e], mathcal B=E[c²/2+c d].
    mathcal B-mathcal A=E[b d]-U,

where c d=b d pointwise. Association gives E[b c]>=F M, so

    2 mathcal A >= F M+U.

The prior upper wedge and clone inequalities give mathcal B<=G M and 2 F mathcal A>=M E b². Hence a hypothetical mathcal B>=2 mathcal A requires V<=F(G-F), in particular G>=F.

A first new bound follows directly from CapDeficit.md: d is convex-order dominated by an independent mixture of a with zero, success weight D/G. Thus Var(d)<= (D/G) E a²-D², and

    E[b d] <= F D + sqrt(V ((D/G) E a²-D²)).

This gives a strict directional certificate whenever the right hand side is below (F M+3U)/2. The next bound uses both cap survivals, rather than just second moments.

## 2. Universal inverse-hazard covariance bound

**Lemma.** For any nonnegative b with log-concave survival and finite variance V, and any d convex-order dominated by the distribution equal to a mean-G exponential with probability alpha=D/G and zero otherwise (same mean D), under arbitrary joint coupling,

    E[b d] <= F D + D sqrt(V) (1+log(G/D)),      D>0.

At D=0 the extra term is 0. This applies to the poset caps because CapDeficit.md gives the Bernoulli mixture with a, and a has log-concave survival with H(0)=1, so it is convex-order dominated by a mean-G exponential (the single-crossing survival argument in HingeNearTie.md). Independent mixtures preserve convex order.

Here is a self-contained proof of the lemma. Put s=-log(alpha) and let T be a mean-one exponential. The dominating mixture has the same law as G(T-s)_+. The cumulative hazard of b, -log H_b(x), is increasing convex; its generalized inverse phi is increasing concave and phi(T) has the law of b. Constant caps are immediate. For continuous caps the inverse is unambiguous, and affine portions or terminal truncations may be handled by the usual generalized-inverse limit.

First the comonotone coupling gives an upper bound even if b and d originally have arbitrary dependence. For an event E with probability p,

    E[d 1_E] <= inf_{lambda>=0} { E[(d-lambda)_+] + lambda p }
              <= inf_{lambda>=0} { E[(G(T-s)_+-lambda)_+] + lambda p }.

The last infimum equals the expectation of the dominating mixture on its top p probability mass (take lambda=0 for p>=alpha, or lambda=G log(alpha/p) for p<alpha). Apply this to each increasing level event of b; the comonotone coupling phi(T),G(T-s)_+ attains that upper bound for every level. Integrating over b-levels yields

    E[b d] <= E[phi(T) G(T-s)_+].

It remains to bound the covariance of phi(T) with the hinge h_s(T)=(T-s)_+. For x>0 define D_0(x)=Cov(1_{T>=x},T) and N_s(x)=Cov(1_{T>=x},h_s(T)). Direct exponential integration gives

    D_0(x)=x exp(-x),
    N_s(x)/D_0(x)= exp(-s)(exp(x)-1)/x,       x<=s,
                 = 1+(1-s-exp(-s))/x,       x>=s.

The ratio is nondecreasing: the first branch is an exponential secant slope, the second follows from 1-s-exp(-s)<=0, and the two branches match at s. Meanwhile phi'(x) is nonnegative nonincreasing by concavity. Integrating the level representation of phi, weighted Chebyshev with the opposing monotonicities under the probability measure x exp(-x) dx yields

    Cov(phi(T),h_s(T))
    = integral phi'(x) N_s(x) dx
    <= (integral phi'(x) D_0(x) dx) (integral N_s(x) dx)
    = Cov(phi(T),T) Cov(T,h_s(T))
    <= sqrt(V) alpha(1+s).

The final inequality uses Var(T)=1 and Cauchy–Schwarz, and the last covariance is alpha(1+s) by direct integration. A concave inverse may be locally approximated by piecewise-linear concave functions; the bounded cap case and the finite-variance case follow by convergence of these integrals. Multiplication by G proves the lemma.

This bound always improves the *universal exponential-moment* variant sqrt(V(2GD-D²)), since the exponential hinge covariance is at most the product of its standard deviation and that of T. The actual-moment bound using E a² can still be sharper, so use the minimum. No independence of the actual cap pair is assumed.

## 3. A stronger lower bound for the opposite gap

Define psi(z)=1-z+z log z for 0<z<=1. We prove

    U >= F M psi(M/F).

As in the earlier moment proof, association gives E[(b-c)1_{c>=x}]>=F H_c(x)-M. Integrating its positive part shows U>=F integral (H_c(x)-z)_+ dx, where z=M/F. Let phi_c be the increasing concave inverse hazard of c. By layer cake,

    integral (H_c(x)-z)_+ dx = integral_{0}^{-log z} phi_c(t) exp(-t) dt.

Since phi_c is nonnegative concave, phi_c(t)/t is nonincreasing. Under weight t exp(-t) dt (total 1), its mean is M. By Chebyshev against the decreasing indicator of t<=-log z,

    integral_{0}^{-log z} phi_c(t) exp(-t) dt
    >= M integral_{0}^{-log z} t exp(-t) dt = M psi(z).

This is a sharp universal consequence of the survival shape, attaining equality for an exponential survival in the integral comparison. It improves the earlier z(1-z)^2/2 lower bound on U. It yields a new necessary condition for any directionally skew pair:

    mathcal B>=2 mathcal A => psi(M/F) <= G/F-1.

Combined with the upper covariance bound in §2, it gives the near-tie improvement below.

## 4. Rigorous rational contradiction at 207/200

Normalize F=1, write g0=G/F, z=M/F and use rescaled moments; assume mathcal B>=2mathcal A and g0<=207/200. Then V<=g0-1<=7/200. The new entropy condition gives psi(z)<=7/200. For 0<=e=1-z<1,

    psi(z)=sum_{j>=2} e^j/[j(j-1)]
          >= p(z):=e²/2+e³/6+e⁴/12.

This follows from the convergent log series (or integrate -log(1-e)); psi decreases in z. Exact rational arithmetic gives p(747/1000)>7/200. Hence z>747/1000 and

    D=g0-z < 36/125.

For fixed positive g0, K(D)=D(1+log(g0/D)) is increasing on 0<D<=g0: subtract values at D<=D' and use log(D'/D)<=D'/D-1 to bound the difference by (D'-D) log(g0/D')>=0. It also increases in g0. Thus

    K(D) <= (36/125)(1+log(115/32))
         < (36/125)(1+32/25),

where log(115/32)<32/25 follows from the sixth-order positive Taylor partial sum for exp(32/25). Both comparisons, including the real logarithm bound, are kernel-checked. Also sqrt(V)<1871/10000.

A hypothetical B>=2A forces E[b d]>=A+U>=(z+3U)/2. By §§2–3 and p(z)<=psi(z),

    z/2+3 z p(z)/2 <= D+sqrt(V) K(D)
                  < (36/125)(1+(1871/10000)(1+32/25)).

But z/2+3 z p(z)/2 is increasing on [747/1000,1], kernel-checked by polynomial difference inequalities. At the lower endpoint it equals approximately 0.412767895, whereas the upper bound is 0.410857344. The strict rational contradiction proves the theorem. D=0 is immediate from the directional gap identity, and g0<1 contradicts the prior variance condition.

## 5. Exact certificates and failed simpler covariance hypotheses

The original second-moment bound and new inverse-hazard bound each provide a sufficient certificate using the smaller upper bound:
    
    F D+min(sqrt(V ((D/G) E a²-D²)), D sqrt(V)(1+log(G/D))) < (F M+3U)/2.

They can be evaluated using extension-rank moments and exact rational upper logarithm approximations. Replacing U by F M psi(M/F) (or a rigorous rational lower partial sum) uses even fewer moments.

In contrast, simpler positive- or negative-covariance guesses fail. Three exact fixtures from independent subset-DP over exterior extensions are included in the replay, using pred masks and cap subset masks:
- n=7, pred=[0,1,0,4,0,8,4], A=81,B=58: E[c d]>E c E d (cross-products 362880>320760).
- n=7, pred=[0,0,1,4,2,0,18], A=45,B=68: E[c d]/E d > E[c²]/E c (2640>2560).
- n=10, pred=[0,1,2,0,1,21,17,8,68,194], A=940,B=730: Cov(b,d)>0 even in the necessary skew-compatible regime G>=F, V<=F(G-F). Positive numerator 1576080 on the exact common moment scale. Thus covariance sign shortcuts are not valid.

## Verification

- QuantileCapGap.lean checks the pointwise skew identity, the covariance certificate algebra, polynomial entropy lower/monotonicity arithmetic, final strict contradiction, real exponential secant slope monotonicity, the second kernel ratio branch, exact logarithm(115/32) bound and monotonicity of D(1+log(g/D)). Lean v4.34.1 matching Mathlib, standard axioms only, no sorry or native_decide. The continuous survival/covariance integral arguments are written, not end-to-end formalized.
- quantile-cap-gap-replay.cjs checks 30,000 ordered cap pairs on 15,000 random posets with arbitrary cap subsets, using exact extension-rank moments, rational logarithm upper bounds (scaled atanh series with positive bounded tail), and rational entropy lower partial sums. 16,086 log certificates, 16,098 actual-moment certificates, 105 log certificates beyond the moment certificate, 17 log certificates beyond both the older clone criterion and previous near-tie window, 58 one-sided ratio cases newly in 207/200 beyond 37/36. All verified, along with the three deliberate counterexamples. No full conjecture or novelty claim.
- Context: Chan–Pak [correlation survey](https://www.math.ucla.edu/~pak/papers/Correlation17.pdf), prior CapDeficit.md, VarianceFacetOdds.md, HingeNearTie.md. The new proof uses inverse hazard concavity, layer-cake and weighted Chebyshev, rather than assuming an unproved covariance sign.
