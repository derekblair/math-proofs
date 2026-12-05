# Agrawal's one-sided binomial KL moment bound for small tilt

For every integer n≥1, every p∈[0,1], K~Bin(n,p), and 0≤x≤1/40, write
X_+ = nD(K/n || p) on K>np, and X_+=0 otherwise. Then

  E exp(x X_+) ≤ 1/sqrt(1−x).

The same inequality holds for X_- defined using K<np, by replacing K,p with n−K,1−p. Logs are natural. D is binary relative entropy with its usual continuous endpoint convention on the support of the binomial law. In particular p=0 and p=1 give deterministic X_+=X_-=0. This proves that interval of Agrawal's Conjecture IV.2 (https://arxiv.org/abs/1904.02291); it does not establish the general conjecture. The proof below is finite-sample and uniform in n,p. The probability arguments are written mathematics; Lean checks only the final scalar chord comparison under its exponential premise, and replay.py checks the elementary exponential and arithmetic enclosures exactly.

## Signed binomial second moment

Assume 0<p<1. Put μ=np, V=np(1−p), m=floor μ, r=μ−m, J~Bin(n−1,p), and U independent uniform on [0,1]. Define R_n(p)=E[(K−μ)_+²]/V. The binomial summation-by-parts formula is
  E[(K−μ) f(K)]=V E[f(J+1)−f(J)].
Indeed E[K f(K)]=np E[f(J+1)], by k choose(n,k)=n choose(n−1,k−1); also E f(K)=(1−p)E f(J)+p E f(J+1). Apply this with f(k)=(k−μ)_+ to obtain
  R_n(p)=Pr(J≥m+1)+(1−r)Pr(J=m)=Pr(J+U≥μ).
This includes integer μ (r=0). Reflection gives R_n(1−p)=1−R_n(p) since the two signed squares sum to the total square, hence R_n(1/2)=1/2.

The displayed tail formula is continuous at every m/n: the mass of J at a boundary vanishes from one summand just as that count is incorporated into the adjacent tail. In each open interval of fixed m, set b_m=Pr(J=m). Differentiating the binomial tail (or telescoping successive derivatives) and differentiating the mass give
  (Pr(J≥m+1))' = b_m (n−1−m)/(1−p),
  b_m' = b_m [m/p−(n−1−m)/(1−p)].
Thus
  R_n'(p)=b_m [r(n−1−m)/(1−p)+(1−r)m/p−n]
         =−b_m r(1−r)/[p(1−p)],
where m=np−r. The derivative formulas apply also to empty upper tails (m=n−1), and n=1 is direct. It follows that R_n is nonincreasing, so R_n(p)≤1/2 on p≥1/2.

In addition, R_n(p)≤1−p on 0<p≤1/2:
- If n=1 the identity above gives R_1=1−p. For n≥2 and p∈[1/4,1/2], every mass of J is at most 1−p, since convolution with any probability law cannot increase the maximum mass of a Bernoulli(p) factor. Hence −R_n'≤1/(4p)≤1 wherever the derivative exists. Integrate the finitely many polynomial pieces from p to 1/2, using continuity.
- If p≤1/4 and np≥1, monotonicity and the explicit value at 1/n give R_n(p)≤1−(1−1/n)^(n−1)≤1−e^−1<3/4≤1−p. The middle inequality follows from log(1+t)≤t at t=1/(n−1).
- If np≤1, the tail identity simplifies to R_n(p)=1−np(1−p)^(n−1), including equality by continuity. Bernoulli's inequality gives (1−1/n)^(n−1)≥1/n, hence R_n(p)≤1−p. Also (1−p)^(n−1)≥exp(−np) throughout np≤1: log(1−p)≥−p/(1−p) and (n−1)p/(1−p)≤np. Thus in that interval R_n(p)≤1−μ exp(−μ).

## Uniform upper-branch mean bound

Let g(y,b)=y log(y/b)−y+b for b>0, with g(0,b)=b. Put ν=n(1−p). On the tilted branch d=K−μ>0,
  nD(K/n || p)=g(μ+d,μ)+g(ν−d,ν).
The Hessian integral gives g(b+d,b)≤d²/(2b) for d≥0. More precisely the coefficient of d²/b at y/b=z>1 is
  h(z)=(z log z−z+1)/(z−1)²=∫₀¹ (1−t)/(1+t(z−1)) dt,
which decreases with z. For 0≤d≤b, g(b−d,b)≤d²/b; the stronger estimate
  g(b−d,b)≤[d²/(2b)](1+d/b)
follows by expanding [(1−v)log(1−v)+v]=Σ_{j≥2}v^j/[j(j−1)] at v=d/b. The j=2 coefficient is 1/2 and the sum of the remaining coefficients is 1/2; extend to v=1 by continuity. Thus when only the crude coefficients are used, E X_+≤[(1+p)/2] R_n(p), using V/μ=1−p and V/ν=p.

For p≤1/2:
- If p≥1/4, the last display and R≤1−p give E X_+≤(1−p²)/2≤15/32.
- If p≤1/4 and μ≤1/4, any positive count on the tilted branch has K≥1≥4μ. Use h(4)<13/45, since log 4<1.4. The coefficient of d²/V is at most p+(1−p)(13/45)≤7/15, and R≤1.
- If p≤1/4 and 1/4≤μ≤1/2, use h(2)<2/5, since log 2<0.7. The coefficient is at most 11/20. Since μe^−μ is increasing up to 1 and e^−1/4≥3/4, the first-interval estimate gives R≤13/16. Their product is below 15/32.
- If p≤1/4 and μ≥1/2, monotonicity from p=1/(2n) gives R≤1−(1/2)e^−1/2≤3/4; the crude coefficient is at most 5/8. Thus E X_+≤15/32.

For p≥1/2, use R≤1/2 and write Y=n−K~Bin(n,1−p). For the lower Poisson term g(Y,ν), the coefficient of d²/ν is at most (1+d/ν)/2, with d=ν−Y>0. The other term has coefficient at most 1/2 in units d²/μ.
- If ν≤5, all nonzero lower-branch Y satisfy d/ν≤4/5, so their coefficient is at most 9/10. For Y=0 add at most (1/10)ν Pr(Y=0)≤(1/10)νe^−ν. Consequently E X_+≤(9/10)pR+(1/2)(1−p)R+(1/10)νe^−ν≤9/20+1/(10e)<39/80, since e>8/3.
- If ν≥5, use coefficient 11/12 on Y≥ν/6, and at most an extra 1/12 on Y<ν/6. Standard Poisson-style Chernoff follows directly from E e^(tY)≤exp[ν(e^t−1)], also for t<0, and gives Pr(Y<ν/6)≤exp[−ν(5/6−log(6)/6)]≤exp(−8ν/15) because log 6<9/5. On this tail d²/ν≤ν. Thus
  E X_+≤(11/12)pR+(1/2)(1−p)R+(1/12)νe^(−8ν/15)
       ≤11/24+7/240=39/80.
  Here νe^(−8ν/15) decreases for ν≥5 and 5e^(−8/3)<7/20.

We have proved E X_+≤39/80 uniformly.

## Tail comparison and cutoff

For u≥0 define A(u)=Pr(X_+>u). The usual binomial Chernoff bound applied to the least count whose upper-branch KL exceeds u gives A(u)≤e^−u. To see this, the upper-branch binary KL increases with k/n, and optimizing the Bernoulli likelihood exponential at that least count k gives Pr(K≥k)≤exp(−nD(k/n || p)); for k=n take the endpoint limit. An empty event is trivial.

Set c=9/50, T=log(1/c)=log(50/9) and A_*(u)=min(c,e^−u). We have ∫A≤39/80< c(T+1)=∫A_*. On [0,T), A−A_* is nonincreasing, and after T it is nonpositive by the Chernoff bound. Thus its sign can change only from positive to nonpositive. For x≥0 weighting by the increasing e^(xu) preserves the comparison: subtract the weight at a sign-change location, after which the weighted difference has nonpositive integral termwise; there remains that location's nonnegative weight times the already nonpositive unweighted integral. If there is no positive segment, the result is immediate. All weighted integrals converge for x<1. The tail MGF identity then gives
  E exp(xX_+) ≤ 1 + x∫₀∞ e^(xu) A_*(u) du
             = 1−c+c exp(xT)/(1−x)
(with x=0 immediate).

It remains to prove
  H(x)=sqrt(1−x)−(1−c)(1−x)−c exp(xT) ≥0.
H is concave, H(0)=0, and H(1/40)>0. The exact arithmetic in replay.py gives
  1.7147<T<1.7149, c(1+1.7147)>39/80,
  exp(1.7149/40)<1.04381, sqrt(39/40)>0.98742.
Consequently the endpoint has certified strict margin greater than 171/5,000,000. The rational exp enclosure at s≥0 uses the sum of degrees 0 through 32 as lower bound and its next term divided by 1−s/34 as tail upper bound (s<34). Lean theorem one_sided_small_comparator verifies the scalar comparison on the full interval with only standard axioms, given exp(T/40)≤1.04381. No full probability formalization or priority claim is made.
