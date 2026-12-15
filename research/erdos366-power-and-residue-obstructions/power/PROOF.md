# Split-prime growth for power members of consecutive 3-full pairs

Let B≥2 and M=2^s3^r, with s≥0 and r≥1.

* If B^M−1 is 3-full, then for each 0≤j≤s and 1≤i≤r it has
  at least two distinct prime divisors p with ord_p(B)=2^j3^i.
  In particular there are at least 2(s+1)r primes congruent to
  1 modulo 3 and at least 2(s+1)(r−k+1) congruent to 1 modulo
  3^k for 1≤k≤r.
* If B^M+1 is 3-full, for each 1≤i≤r it has at least two
  distinct prime divisors p with ord_p(B)=2^(s+1)3^i.
  The corresponding counts are 2r and 2(r−k+1).

In particular, in the still-open exactly-two-split-prime branch,
a 3-full predecessor of a sixth power or ninth power is impossible;
a 3-full successor of a ninth power is impossible. This is not an
unrestricted exclusion of either such power family, nor a solution
of the full Erdős question. B may itself be an arbitrary power.

## Proof

Write F(T)=T²+T+1. The unsigned block at (0,i) is
F(B^(3^(i−1))). For j≥1 the signed block at (j,i) is
F(−B^(2^(j−1)3^(i−1))). All stated predecessor blocks divide B^M−1
by factoring t³−1 or t³+1 and noting that the corresponding
exponent divides M. The successor blocks are the same signed
blocks at j=s+1: t=B^(2^s3^(i−1)), so t³+1 divides B^M+1
because 3^(r−i) is odd.

In both cases remove the factor gcd(3,F(±t)), obtaining Z.
There is no factor 2 and the factor of 3 occurred only to
valuation one, since F(3u+1)=3+9(u²+u). A prime p|Z has
ord_p(±t)=3: (±t)³=1 modulo p, and if ±t=1 modulo p
then F(±t)=3 modulo p, impossible for p≠3.
With the plus sign, t=B^(3^(i−1)); its order is exactly 3 iff
ord_p(B)=3^i. With the minus sign, t=B^(2^(j−1)3^(i−1));
ord_p(−t)=3 yields ord_p(t)=6 (p is odd), and by
ord_p(B^d)=ord_p(B)/gcd(ord_p(B),d) this forces
ord_p(B)=2^j3^i. These exact orders make all distinct blocks'
off-3 prime supports disjoint.

Every p|Z has the same valuation in its block as in the
neighbor B^M±1. Indeed p≥7 since ord_p(t) is 3 or 6 and
p≠3. It divides t³−1 or t³+1 but not its factor t−1 or
t+1, respectively (their gcd with the block divides 3).
The quotient of outer exponent by the corresponding inner
exponent is a power-of-2 times a power-of-3 in the minus
neighbor case, or a power of 3 in the plus neighbor case.
It is coprime to p. The geometric sum factor evaluates to
that quotient or its sign modulo p, proving valuation
preservation in each case. Thus each Z is 3-full.

If a nontrivial Z were a prime power p^a, a≥3. Write
y=t in the unsigned block and y=t−1 in the signed block,
so F(±t)=y²+y+1. If 3|F(±t), Nagell excludes
y²+y+1=3p^a for y>1. Otherwise the classical n=3
Nagell–Ljunggren case forces y=18. This gives t=18 in the
unsigned case and t=19 in the signed case. These bases
are not perfect powers, so the inner exponent is 1:
the unsigned predecessor has B=18, and 17 divides B−1
to valuation one. The signed predecessor has B=19 and
an even M, so 5 divides B²−1=360 to valuation one; the
signed successor has B=19 and an odd M, so 5 divides
B+1=20 to valuation one. These valuations are preserved
in B^M±1 by the same geometric sum argument since M
has only prime factors 2 and 3. Every exceptional case
therefore contradicts 3-fullness.

Finally, Z=1 requires F(±t)=3, hence a signed block and
t=2, which forces B=2 and inner exponent 1. Every
predecessor case B=2, r≥1 is already excluded: 7 divides
2³−1 to valuation one and remains so when raised by
M/3, which is coprime to 7. In the successor case the
inner exponent 1 requires s=0 and i=1. For r=1 the
neighbor is 9, not 3-full; for r≥2, 19 divides 2⁹+1=513
to valuation one and remains so when raised by M/9,
which is an odd power of 3. This removes all empty
block exceptions.

Every Z therefore contains at least two primes, all
congruent to 1 modulo its prescribed exact order. The
count follows since each prime has only one order.

## Sources and scope

* [Erdős #366, including original consecutive 3-full question](https://www.erdosproblems.com/366).
* [Bugeaud–Mihăilescu, Math. Scand. 101 (2007), Introduction](https://journals.msp.org/mscand/article/view/659)
  credits the established 3|n case of the classical Nagell–Ljunggren
  equation. Taking n=3 gives the unique nontrivial y=18 case above.
* [Bennett–Patel–Siksek, Mathematika, §3](https://arxiv.org/pdf/1603.08901)
  cites Nagell's 1921 classification y²+y+1=3t^e, e>2.
* The order-block argument is an application of these known
  results, not a claim of priority for them. Lean controls
  below check exceptional arithmetic and the final block-count
  numeric identity. They do
  not formalize Nagell or the whole graph-free number-theory proof.
