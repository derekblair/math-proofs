> **Scope correction (Dec 1, 2026).** Do not rely on Section 1's unrestricted signed order-five claim below. The cited Case 2 coefficient in A44 is incorrect, and the general negative-argument pure-cube exclusion is not established by that proof. See the [verified replacement cases and independent local grid](../erdos366-signed-cyclotomic-audit-and-grid/PROOF.md). Positive order-five and selected signed layers remain justified as specified there. The independent base-two valuation section and finite search do not rely on the disputed step.

# Beyond 2–3-smooth perfect powers

Let E_3(N) be the primes whose valuations at N are nonzero modulo 3. We ask
for necessary conditions when N = x^e - 1 or x^e + 1 is 3-full, for x > 1.
These restrictions are not a solution of Erdős #366.

## 1. Allowing an arbitrary 5-power in the exponent

Put e = 2^k 3^l 5^a, with k,l,a nonnegative integers.
The following sets of distinct multiplicative orders at primes in E_3(N)
are forced:

* Minus: 2^i 3^j for 0 <= i <= k, 1 <= j <= l;
  2^i 5^j for 0 <= i <= k, 1 <= j <= a;
  and 2^i for 2 <= i <= k except i = 2 when a > 0.
* Plus: 2^(k+1) 3^j for 1 <= j <= l; 2^(k+1) 5^j for 1 <= j <= a;
  also 2^(k+1) for k >= 1 except k = 1 when a > 0.
  If k >= 1, x must be even.

In particular the minus neighbor needs at least
(k+1)(l+a) + max(k-1,0) - [k >= 2 and a > 0] exceptional primes, and the
plus neighbor needs at least l+a + [k >= 1] - [k = 1 and a > 0].
The omitted order 4 is still forced if the relevant x^2+1 has no factor 5.

### Proof of new components

For d = 2^i 5^j, j >= 1, the cyclotomic factor is Phi_5(z), where
z = x^(5^(j-1)) if i = 0, and z = -x^(2^(i-1) 5^(j-1)) otherwise. The only
possible ramified prime in Phi_5(z) is 5. It divides if and only if z = 1
modulo 5 and then its valuation is 1: substitute z = 1+5t into
1+z+z^2+z^3+z^4, keeping terms modulo 25. For every prime p != 5 in the
factor, z has exact order 5, since z^5 = 1 mod p and z=1 would imply p=5.
This gives x of exact order d (for negative z, -z has order 10; p is odd).
Thus p is not 2, 3 or 5. Since p does not divide 2e, T^(2e)-1 is squarefree
modulo p, so p cannot occur in any other cyclotomic factor and its valuation
is identical in N.

If these unramified valuations were all multiples of 3, Phi_5(z) would be
a cube or 5 times a cube. The former is impossible even for negative z by
Tran Duc Son's 2026 result [1]. The latter is impossible by Dupuy's theorem
as stated by Chen–Mihăilescu [2, Thm. 1.1], since the relative class number
of Q(zeta_5) is 1. Indeed the entire class number is 1 by Minkowski:
the bound for ideal norms is (4/pi)^2 (4!/4^4) sqrt(125) < 2. The trivial
Y=1 case of [2] cannot intrude, since for |z| >= 2, Phi_5(z) >= 11
(for z <= -2, use (|z|^5+1)/(|z|+1) >= |z|^4/2 and check z=-2).
So the factor really supplies an exceptional prime.

For any 3-component d = 2^i 3^j, all unramified primes of order d fail to
divide 2e: 5 cannot have order divisible by 3. Therefore their valuations
still transfer from the factor to N. The same applies to the 2-components
d >= 8, and to d=4 if a=0 or if 5 does not divide the factor. The classical
quadratic non-cube arguments in the original 2–3-smooth proof still apply,
but two of the finite exceptional checks need updating when powers of 5
are allowed:

* x=18, d=3: the minus case is still killed by the unramified valuation
  v_17(x-1)=1.
* x=19, d=6: in the minus case, x^3-1=18*381 includes 127 exactly once;
  since 127 does not divide 2e, its valuation transfers. For plus,
  d=6 forces k=0, so e is odd and v_2(19^e+1)=v_2(20)=2.
* x=2, d=6: minus still has v_7(x^3-1)=1. Plus has k=0; at l=1, odd
  LTE gives v_3(2^e+1)=1+l=2; at l>=2, v_19(2^9+1)=1 is still
  an unramified valuation and 2^9+1 divides N.

Different factors above force different orders and hence different primes.

### A route for other primes

For an odd prime r >= 29 with 3 not dividing h_r^-, Chen–Mihăilescu
[2, Thm. 1.2] rules out Phi_r(z)=Y^3 and r Y^3 for both signs |z|>1.
The same argument supplies orders 2^i r^j, with i,j in the ranges used
for 5, provided r is the **largest** prime divisor of e. Valuations
transfer by LTE rather than global polynomial squarefreeness: a prime p
of order divisible by r is necessarily >r and cannot divide e, so its
valuation at x^e - 1, or x^e + 1 in the plus-order case, is unchanged
from the first eligible cyclotomic factor. The source's stated exception
for negative bases below r=29 cannot be ignored. This statement does not
require or assert that infinitely many such r have 3 not dividing h_r^-.

## 2. A separate radical route: a weighted abc gap

Conditionally on ordinary abc, for every eps>0 and all 3-full m<n,
writing h=n-m, g=gcd(m,n), and D(u)=u/rad(u)^3, we have

    h >= C_eps n^(1/3-eps) (D(m)D(n))^(1/3),

with C_eps>0 independent of m,n. This is a uniform gap, stronger for numbers
with many, or very high, prime exponents above 3. It holds without assuming
m,n coprime. The cruder power-only bound follows by dropping D.

Proof: apply abc to the primitive triple (h/g,m/g,n/g) and bound its
radical by (h/g)rad(m)rad(n) = (h/g)(mn/(D(m)D(n)))^(1/3).
If the abc exponent is 1+delta, rearrangement gives

    h >= C_delta g^(delta/(1+delta))
           n^(1/(1+delta)) (D(m)D(n)/(mn))^(1/3).

Use g>=1, mn<=n^2, and choose delta>0 small enough that
1/(1+delta)>=1-eps. In particular, if n is an e-th power, then D(n)
is at least n^(1-3/e), yielding h >= C_eps n^(2/3-1/e-eps).
The analogous statement for the smaller side uses a constant factor
if m >= n/2; if m < n/2, the trivial gap h > n/2 is stronger.

Under the separate explicit quality bound c < rad(abc)^(7/4) (a
consequence of Baker's explicit abc conjecture, not known),
any pair of consecutive 3-full m,n=m+1 would necessarily have

    D(m)D(n) < m / n^(5/7) < n^(2/7).

In particular, this excludes either member being an e-th power for e>=5.
An elementary direct check of that last conclusion is
rad(mn) < n^(1/3+1/e) <= n^(8/15), so n > rad(mn)^(7/4).
No conditional bound here excludes every possible pair, and none is
used in the unconditional cyclotomic proof.

## References

1. Tran Duc Son, "On the Nagell–Ljunggren equation (x^5-1)/(x-1)=y^3",
   Integers 26 (2026), A44.
   https://math.colgate.edu/~integers/aa44/aa44.pdf
2. Han Chen and Preda Mihăilescu, "New Conditions on the Nagell–Ljunggren
   Equation", Chin. Ann. Math. Ser. B 47 (2026), 389–412.
   https://camath.fudan.edu.cn/camb/ch/reader/create_pdf.aspx?file_no=47B208&flag=1

## 3. An unconditional valuation-forcing example

For base 2, all 2–3–5-smooth exponents e>=3 are ruled out on the minus side,
independent of any restriction on the prime support of the neighbor.
If 3|e, the prime 7 has valuation exactly one because ord_7(2)=3,
v_7(2^3-1)=1 and 7 does not divide e. If 5|e the corresponding prime is
31, with order 5. If neither, then e is even and v_3(2^e-1)=1 since
3 does not divide e.

On the plus side for the same exponent family, all odd e and all e with
1<=v_2(e)<=5 are ruled out. For odd e, if v_3(e)<=1 then v_3(2^e+1)<=2;
otherwise 19 occurs with valuation 1 because 2^9+1=3^3*19, e/9 is odd
and 19 does not divide e. For v_2(e)=1, if v_5(e)<=1 then v_5(2^e+1)<=2;
otherwise 41 occurs with valuation 1 because 2^10+1=5^2*41 and e/10 is
odd and prime-to-41. For v_2(e)=k in {2,3,4,5}, use the respective
valuation-1 prime divisors 17, 257, 65537, 641 of 2^(2^k)+1. They
are outside the exponent support, so lifting preserves the valuation.

This leaves the plus side at high 2-adic exponent and is not a statement
that all Fermat numbers fail to be 3-full. It uses only exact factorizations
and the lifting-the-exponent lemma, not either cited Diophantine theorem.
