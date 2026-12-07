# Exact adjacent cubefull search in deterministic soft-O(X^(10/39))

**Scope.** Return all positive n with n+1<=X and both n,n+1 cubefull, or certify there are none in this finite range. No statement about existence in the unbounded problem, literature optimality, or Lean. In particular this is not the unrelated one-sided norm search t²+B. Use deterministic bit complexity; O-tilde hides powers of log X.

Each endpoint has a representation a³ b⁴ c⁵ with positive integer bases: choose b or c at a prime with exponent residue 1 or 2 mod 3 respectively, and assign the remainder to a. No need to enforce squarefree modes. Stream the six dyadic scales, [2^i,2^(i+1)) for each base, with lower monomial products <=X. Skip any boxes whose endpoint value ranges cannot contain an adjacent pair. Let N be the larger of the two lower monomial products. In every box retained, each lower product is comparable to N within fixed factors (since upper products are at most 2^12 times their lower products). Actual endpoint values of solutions are ≍N. Small bounded N is direct.

## Two elementary box algorithms

* Enumerate the endpoint from the smaller of the two Cartesian products of three bases and test the other endpoint independently for cubefullness. Across all boxes using this branch the independent tests can be batched. With Y=floor(X^(1/7)), sieve primes <=Y and let P be their squarefree product. A product/remainder tree computes P mod each tested integer n at soft-linear cost in the bit sizes of P and of the batch. Let g=gcd(P,n); check g³|n and remove every full prime power supported on g by repeated gcd and division. The remaining primes exceed X^(1/7), so total multiplicity is at most six. This residual is cubefull iff it is 1 or an exact d-th power with d∈{3,4,5,6}: at most two primes can occur if cubefull, and when two occur both exponents are exactly 3. Thus all tests cost O-tilde(X^(1/7)+number of tested records), by fast integer arithmetic.
* Fix all four bases of exponents 4,5. Write the resulting row K u³−L v³=±1. The ratio u/v differs from (L/K)^(1/3) by O((u/v)/N) in the box; reducedness follows from the difference 1. Since the product of the two cube-base scales is <=N^(2/3), Legendre's criterion shows u/v is a convergent, for all sufficiently large N, of a rational approximation to (L/K)^(1/3) with sufficient O(log N) precision. Check these O(log N) candidates exactly in the original equation and box. Works in either orientation.

## Two constructive tangent-tensor box algorithms

Fix both bases of either exponent 4 or exponent 5, whichever class has the smaller total log size across the two endpoints. Let r be the remaining noncube exponent (r=4 or 5). The resulting row K a³ b^r − L c³ d^r=±1 has bases in dyadic ranges A,B,C,D respectively. In the notation below p=3 and q=r; swap the two pairs of variables, their scales, and exponents if desired. Define
  s=(b/d)(D/B), t=(a/c)(C/A), f(s)=lambda s^(-q/p),
  lambda^p=(L/K)(D/B)^q(C/A)^p.
Then s,t∈[1/2,2], lambda lies in a fixed positive compact interval and |t-f(s)|≪N^-1 for all solutions. The last two facts follow from comparability of the lower products and taking p-th roots of the equality. Lambda and all needed function values can be bracketed by rational fixed-degree root isolation in poly(log N) bit time.

For J=1 or 2, use the 2(J+1) monomials t^i s^j (i=0,1; j=0..J); let d0=2(J+1). Let w contain the raw integers a^i c^(1−i) b^j d^(J−j). Normalize each coordinate by A^i C^(1−i) B^j D^(J−j) to get z. Then z=rho (t^i s^j), with rho=(c/C)(d/D)^J bounded by a constant. Divide the s-axis into intervals of length H=1/(large constant * ceil((AC (BD)^J)^(1/(d0−1)))). At the rational center s0 of such interval let P have as columns the Taylor coefficients of orders 0 through d0−1 of the vector (lambda^i s^(j−iq/p)). The exponents are distinct: q/p is nonintegral for p,q∈{3,4} or {3,5}, and j=0..J. Its derivative Wronskian is a nonzero generalized Vandermonde, so P and P^-1 have bounded norms uniformly on the compact interval. Approximate P by a rational P' at precision O(H^d0), with bounded inverse and bounded bit length, using f(s0) and rational binomial coefficients.

Let Z be the rational map sending raw w to diag(1,H^-1,...,H^-(d0−1)) P'^−1 z. True solution vectors in this interval have ||Zw||≤R for a fixed R, provided N^-1≪H^(d0−1): the Taylor truncation and rational approximation have errors O(H^d0), and t-f(s)=O(N^-1). In these circumstances
  |det Z| ≍ H^(-d0(d0−1)/2) / [(AC)^(d0/2)(BD)^(Jd0/2)].
Choose the fixed constant in H sufficiently large to force |det Z|>2^(d0(d0−1)/4) R^d0; the small raw-error condition holds with fixed R for sufficiently large N whenever AC (BD)^J≤N^(1−eta) for fixed eta>0. Exact rational LLL (apply integer LLL to a common positive integral multiple and rescale) produces an integer change of basis. If b_i* are Gram–Schmidt lengths of the reduced basis, size reduction and the 3/4 Lovász condition give ||b_i*||≤2^((d0−i)/2)||b_d0*||. Hence ||b_d0*||>R. Any true lattice vector then has its last reduced-basis integer coordinate zero. The last row of the inverse unimodular change yields a nonzero integer functional on w, computed without knowing any solutions.

Translate this functional into Q(s,t)=P0(s)+t P1(s), where each polynomial has rational coefficients and degree at most J, and normalize all coefficients by their maximum absolute value. Every solution satisfies Q(s,t)=0 and thus |P0(s)+f(s)P1(s)|≪1/N. Replace lambda by a rational approximation of absolute error ≤1/N and enlarge the threshold by a fixed factor. This now gives an exact algebraic sublevel set: using v=s^(1/p), multiply by v^q, and isolate roots of the two rational polynomial threshold equations; degrees ≤pJ+q. The coefficients of the normalized function remain uniformly controlled. The order-0-through-(d0−1) derivative Wronskian of the same distinct powers is uniformly invertible, so at each s at least one derivative has absolute value ≥c>0 for the normalized coefficient vector. By bounded derivatives (including next order), a fixed short grid can ensure on each cell one such derivative stays uniformly away from zero. On a sublevel component inside a cell, at j+1 equally spaced points the divided-difference theorem gives c≪(1/N) length^−j for that derivative order j. An order-0 cell contributes nothing for large N. Thus there are O(1) sublevel intervals each of length O(N^(-1/(d0−1))) (component count follows from fixed-degree threshold isolation). Expand endpoints to outward rational precision O(N^-2).

A normalized subinterval of length <const/(BD) yields reduced b/d from midpoint continued fractions: multiply midpoint by B/D and use Legendre with d<2D. Split the sublevel cover into O(1+BD N^(-1/(d0−1))) intervals of that length if needed. For each candidate recover t exactly from Q(s,t)=0 when P1(s) !=0. If both P0(s) and P1(s) vanish, recover a/c from f(s) by the same single-target continued fraction principle as the elementary fixed-kernel row, since AC≤N^(2/3). If P1(s)=0 but P0(s) !=0 reject. Exact test for difference ±1, proper boxes and global cap. Roots, interval endpoints, LLL and each convergent set are all processed in poly(log N) bit time. Coprimality required for reduced rational representation is automatic from gap 1 for each variable pair.

## Cost and selection

Normalize logs by log N. Let m be total log of all six bases, k total log of the four noncube bases, h total log of the two fifth-power bases, f the smaller of the fourth/fifth totals, g=k−f the larger, and a=m−k the cube total. Then 3m+k+h≤2, hence 3m+k+f≤2 and 0≤f≤k/2. The first two algorithms cost exponents at most m/2 and k.

For J=1 choose independent ratio corresponding to the smaller of AC,BD by swapping pairs if needed. Its log is <=2/7 because its and the other product logs bear weights 3 and r>=4. Thus the sublevel cover needs O(1) pieces. AC BD≤N^(2/3) ensures Taylor perturbations are small, and including both fixed bases the exponent is f+(a+g)/3=(m+2f)/3.

Put R0=10/39. Use any of the three previous branches whose bound is ≤R0. Otherwise m≥2R0, k≥R0, and f≥(3R0−m)/2. Then g=k−f≤2−3m−2f≤2−7R0=8/39. For J=2 use the noncube independent ratio (its pair scale has log g). The actual budget yields 3a+4g≤2, hence a+2g≤(2+2g)/3≤94/117<1, which validates Taylor perturbation. Its exponent is
  E = f+(a+2g)/5 + max(0,g−1/5) = (m+k+3f)/5 + max(0,g−1/5).
If g≤1/5, k+f≤2−3m and f≤(2−3m)/3 imply E≤2/3−4m/5≤2/3−8R0/5=R0. Otherwise E=(m+6k−2f−1)/5≤(11−17m−8f)/5≤(11−13m−12R0)/5≤(11−38R0)/5<R0. This covers every box; decisions can be by exact comparison of monomials and rational powers (or compare exact computed upper work counts up to constants), since all exponent expressions have fixed rational coefficients. There are polylog many boxes and N≤X. Deterministic batch sieve overhead is smaller. Dedupe outputs by deterministic sorting.

## Context, not a priority claim

Blomer–Schöbel, *Twins of powerful numbers*, doi:10.7169/facm/2013.49.2.12, count pairs rather than provide this exact bounded search and use dyadic split, binary forms and Huxley's near-curve bounds. Heath-Brown's approximate determinant and Reuss (arXiv:1212.3150) provide related product-variable counting precedents. Elkies (arXiv:math/0005139) provides a central computational precedent for linear approximation and lattice reduction near curves. No priority or global best claim is made.

## Exact controls

Run with Python 3 and SymPy: `python geometry.py`, `python geometry6_quick.py`
(or `python geometry6.py` for the 60-row run), `python farey.py`, and
`python controls.py`. These exercise the lattice certificates and exact
algebraic recovery on planted gap-one rows with arbitrary coefficients;
the plants are not actual adjacent cubefull pairs. The controls also
recheck the dispatcher arithmetic and cubefull membership on small caps.
They do not implement the complete dispatcher, benchmark the asymptotic
bound, or constitute a Lean proof.
