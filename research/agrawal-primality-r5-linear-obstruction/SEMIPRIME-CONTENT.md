# A content barrier for semiprime candidates at degree five

Status: written proof and exact arithmetic replay, not Lean-checked.
This does not settle the full Agrawal primality conjecture.

Let N=pq be a product of distinct primes p<q and suppose p,q != 5.
If the conjecture's polynomial test holds at N and r=5, reduce
coefficients modulo q. In characteristic q the binomial theorem
and `X -> X^q` give an automorphism of the cyclic polynomial quotient,
as gcd(q,5)=1. Undoing this automorphism gives
`(X-1)^p = X^p-1 mod (q, X^5-1)`. Thus q divides the content
(the gcd of the five coefficients) of the corresponding integer
cyclic remainder. There is a symmetric local test at p, but the
one at q already supplies a finite list of possible q for each p.
The integer remainder is nonzero for any p != 5: equality in
the characteristic-zero cyclotomic ring would give 5^p=5 by norms,
since x -> x^p permutes the four primitive fifth roots.

For p=2 the cyclic content is 2 directly. For odd p, let
`x^4+x^3+x^2+x+1=0`, `u=x-1`, and
`w=2-x-x^(-1)=3+x^2+x^3` in the cyclotomic ring. Then
`w^2=5w-5`, `u^2=-x*w`, and `u` has norm 5, so `u` is
invertible modulo every q != 5. Write `s=(p-1)/2` and
`w^s=A+B*w`, computed by doubling in the rank-two integer ring.
The local congruence is equivalent to these two coefficient tests:

| p mod 5 | RHS for w^s | Integer whose prime factors may contain q |
|---|---|---|
| 1 | (-1)^s | gcd(A-(-1)^s,B) |
| 4 | (-1)^(s+1) | gcd(A-(-1)^(s+1),B) |
| 2 | (-1)^(s+1)*(3-w) | gcd(A-3*(-1)^(s+1),B+(-1)^(s+1)) |
| 3 | (-1)^s*(3-w) | gcd(A-3*(-1)^s,B+(-1)^s) |

Indeed `u^p=u*(-x*w)^s`; divide the target by u and multiply by
`(-1)^s*x^(-s)`. For residue 1 the quotient of the target by u is
1; for 4 it is `-x^(-1)`. For residue 2, `s=3 mod 5` and the
quotient `1+x` becomes `x^2+x^3=-(3-w)` after multiplication
by `x^(-s)`. For residue 3, `s=1 mod 5` and the quotient
`1+x+x^2` becomes `x^(-1)+1+x=3-w`. In the monic standard basis
`1,x,x^2,x^3`, the insertion of `A+B*w` gives
`(A+3B,0,B,B)), so the coefficient test is equivalent even when
the cyclotomic polynomial is reducible modulo q. At `X=1` the
original congruence holds identically, and the two factors are
relatively prime modulo q. This proves the equivalence.

The rank-two norm of w is 5; the norm of 3-w is -1. Consequently,
if p is 2 or 3 mod 5, any compatible q must meet the strengthened
necessary condition `5^((p-1)/2)=-1 mod q`. If q is 1 or 4 mod 5,
then 5 is a quadratic residue modulo q. Comparing the 2-adic
valuation of the order of 5 gives
`v2(q-1) >= v2(p-1)+1`. This is a filter, not a contradiction
in general.

## Exact replay

Run `node verify_semiprime_content.js 12000`. The replay computes
the two-coordinate contents for each of the 1,437 primes p<=12000
other than 5 (including p=2), strips all prime factors at most p
and completely factors the remainder. For 67 of these p there is
at least one factor q>p, giving 72 possible pairs. Every one has
`(pq)^2=1 mod 5`; none is a counterexample. **This excludes all
distinct-prime semiprime candidates of degree five with smallest
factor at most 12,000, with no bound on the larger factor q.**
An independent implementation using five-coordinate cyclic convolution
agreed with the quadratic content away from powers of 5 for all 302
primes p<=2000, other than 5.

It says nothing about prime powers, more than two prime factors,
larger p, other r, or the general conjecture.
