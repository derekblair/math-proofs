# An elementary discrete backend for the sharp critical KL potentials

Written simplification, not Lean-verified. It replaces all real Gamma and Stirling dependence of the critical [gamma potential](RANDOM-BUDGET-CRITICAL-GAMMA-POTENTIAL.md) and [sparse urn construction](RANDOM-BUDGET-CRITICAL-POLYA-LOWER.md). No new asymptotic claim and no priority claim. This backend is designed to reduce the formalization to elementary finite products, scalar log inequalities and stopped expectation.

## Uniform finite-product comparison without Stirling

In every application the initial shift a is a positive integer or half integer, and subsequent updates add integers. Thus x=A−R always has fixed residue θ modulo one, with θ=1 for positive integers and θ=1/2 for half integers. Define on this progression
```
G(θ)=1,   G(x+1)=x G(x);
Q(x)=G(x) exp(x) x^(1/2−x).
```
This is a finite Pochhammer product. Its normalized successive ratio obeys
```
log Q(x+1)−log Q(x)=1−(x+1/2) log(1+1/x).
```
For y≥1 the elementary symmetric inequalities are
```
2(y−1)/(y+1) ≤ log y ≤ (y−1/y)/2.
```
The lower is equivalent to log(1+t)≥2t/(2+t) at t=y−1; it also follows immediately by differentiation from y=1. The upper follows by integrating the convex function 1/u on [1,y] below its chord, or by sinh(v)≥v for v=log y≥0. Substituting y=1+1/x gives the exact two-sided ratio bound
```
−1/(4x(x+1)) ≤ log Q(x+1)−log Q(x) ≤ 0.
```
Indeed the two symmetric rational expressions after multiplication by x+1/2 are 1 and (2x+1)²/[4x(x+1)]=1+1/[4x(x+1)]. The negative errors telescope, since 1/[x(x+1)]=1/x−1/(x+1). For either θ, Q(x) is trapped in [Q(θ) exp(−1/(4θ)), Q(θ)], explicit positive constants. On the integer progression G(k)=(k−1)!, so this same calculation proves
```
k^k exp(−k)/(k−1)! = sqrt(k)/Q(k) ≍ sqrt(k).
```
No version of Stirling is needed, even for the terminal lower construction.

## Replace the potential, preserve both normalized transition ratios

Set F(A,R)=sqrt(A) exp(A) G(A−R)/A^(A−R) in place of the real Gamma expression. Exactly as before,
```
F(A,R)=Q(A−R) sqrt(A/(A−R)) exp(g_A(R)),
F(A+1,R+1)/F(A,R)=e (A/(A+1))^(A−R−1/2),
F(A+1,R)/F(A+1,R+1)=(A−R)/(A+1).
```
The first formula is a direct rewrite; the last needs just the finite-product recurrence. Thus the previous potential proof, including its urn law and lower control, uses precisely the same transition ratios with uniform two-sided comparison. The scalar optimized old step needs no derivative maximum: for K>0, 0≤z≤K and y>0, apply weighted AM–GM to K copies of 1−z/K and one copy of y+z (or use their logarithms and log u≤u−1). Their weighted average is (K+y)/(K+1), exactly the required optimized bound. Equality occurs where the two entries agree.

Use also the elementary quadratic upper bound
```
log(1−u) ≤ −u−u²/2   for 0≤u<1.
```
It follows from the symmetric log lower at y=1/(1−u), since −log(1−u)≥2u/(2−u) and the difference between that rational function and u+u²/2 is u³/[2(2−u)]. If the optimized conditional ratio is ≤exp(C_h/(A+1)²), replace F by F exp(C_h/A) to obtain an exact ordinary-step supermartingale:
```
1/(A+1)² ≤ 1/A−1/(A+1).
```
The multiplicative correction is uniformly bounded since A≥1/2 and unchanged at required new arrivals. The analogous finite sum for the lower construction is bounded by 2/a when a≥1, using 1/A²≤2(1/A−1/(A+1)). No infinite sums are necessary in either correction.

## Boundary shift by direct algebra

At the earliest possible first success the potential uses A=N+1/2, so the saddlepoint at r=N must be handled. For j=N−R and d=1/2, direct subtraction gives, with the zero term continuous at j=0,
```
g_N(R)−g_(N+d)(R)
 = d log((N+d)/(j+d)) + j log(j/(j+d)) + j log((N+d)/N).
```
For N>0 the middle term is nonpositive and the last term is at most jd/N≤d by log(1+x)≤x. Thus the same comparison is obtained using no improper integral; the sqrt((N+d)/(j+d)) prefactor covers the first term. For N=0 also R=0 and the comparison is immediate.

Away from this half shift, the exponent gap comparison can use just the derivative of g_b(R) in b and the two elementary log inequalities for 0≤u<1:
```
u²/2 ≤ −log(1−u)−u ≤ u²/(1−u).
```
Integrate with u=R/b to get the required quadratic lower for A≤N and an upper when R/A≤1/2. The upper integral differs by at most a factor two from the earlier power-series estimate, which suffices for the sparse-urn constants. At an endpoint R=b use continuity. This removes power series from the horizon comparison.

## Exact rational identities

The following controls verify both elementary correction identities across 300,000 positive half-lattice indices. The real scalar inequalities and martingale proofs are analytic.

```js
let edges=0,telescope=0;
for(let v=1n;v<=300000n;v++){
 // x=v/2, y=(v+2)/v. Both resulting expressions have denominator v(v+2).
 const direct=(v+1n)*(v+1n), correction=v*(v+2n)+1n;
 if(direct!==correction)throw Error("trapezoid identity");
 // 1/(x+1)^2 <= 1/[x(x+1)].
 if(4n*v*(v+2n)>4n*(v+2n)*(v+2n))throw Error("finite correction");
 edges++;telescope++;
}
console.log({edges,telescope});
```
