# Correction: retain the canonical squarefree-class gate

The unique canonical representation is n=a_3^3 a_4^4 a_5^5 with
a_4,a_5 squarefree and gcd(a_4,a_5)=1. For a prime of original
exponent 3k+r (r=0,1,2), take v_p(a_3)=k if r=0 and k-1
otherwise, and place the prime once in a_{3+r} if r>0. In
particular a_3 can be nonsquarefree, even if no prime occurs in
a_4 or a_5 (example n=2^9). The previous .22170 all-swap rule
silently invoked squarefreeness of the recovered w-base for
w=3 and is not valid. Its files/tapes are not used below.

For p<q, write A=p+i,B=q+j. The high degree is 2pq+qi+pj and
p<q<2p. The sole nonzero excess strictly below q is p, uniquely
at (i,j)=(0,1). For p=3 the revised dispatcher isolates only
that original (p,q+1) shape, where it recovers class q in {4,5}
and uses the ordinary large-degree bound d+q for ALL the
remaining nonminimal high shapes. This is safe even when the
ordinary degree bound is attained at the transpose proper.
For (4,5) the original recovers class 5 and the transpose
recovers class 4. Both p and q are <2p, the only isolated
nonminimal excesses before 2p. The remaining degree bound
d+2p is safe. Other branch code is unchanged from the
earlier derivation, including the two-projection p-unit mass
discount derived without any arithmetic squarefreeness premise.

Thus the only four selected cusp rules recover w in {4,5}:
(u,w)=(3,4),(3,5),(4,5),(5,4). The p-adic recovered v=a_w
is squarefree; its primes are disjoint from all opposite
endpoint factors. The full-contact gamma!=0 route first
checks v|gamma via gcd(v,b_w)=1, presieves all eligible divisors
of gamma under the existing explicit v gate, rejects nonsquarefree
v, and discards only primes dividing u*w*(w+1); their lost
product is bounded independently of X precisely because v is
squarefree. In the zero-gamma branch K=b_u^u v^w, the only
primorial valuations tested are w−1,w,w+1. Because u does not
divide w in each of these four pairs and gcd(b_u,v)=1, the
valuation-w mask finds exactly v. There is no reliance on b_u
being squarefree: it may be class 3 and its prime valuations
enter K in multiples of u. The separate held a_r factor for
the inherited q-root CRT is handled by the existing fully
factored prime-power method, not by the v-only bounded-prime
discard; its sieve gate follows from the common overhead.
The ordinary scan fallback for the nonzero gamma branch and
both sign/endpoint wirings remain in the corrected dispatcher.

Minimal-degree mirrored K-recovery from the pinned .22180
proof is not a new appeal to class-3 squarefreeness: in that
existing branch the asymmetry explicitly recovers all multiples
of p in a product with the OTHER base in squarefree class q.
It is unmodified by these revisions.
