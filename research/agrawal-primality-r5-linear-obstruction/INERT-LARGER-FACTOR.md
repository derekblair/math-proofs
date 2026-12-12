# Larger inert factor: a product-of-orders filter at r=5

Status: written reduction and exact finite screen, not Lean-checked and
not a resolution of the primality conjecture.

Suppose the larger prime factor q in a distinct-prime semiprime pq is
odd and inert modulo 5, while the test is nontrivial, i.e.
`(pq)^2 != 1 mod 5` and `p,q != 5`. Then p must be 1 or 4 mod 5,
because modulo 5 a product of two nonsquares is a square. The local
criterion of SEMIPRIME-CONTENT.md says that the r=5 test requires
`w^((p-1)/2)=±1` in the quadratic subfield at q. The smaller prime
p=2 is excluded separately by its integer cyclic content 2. Thus
`ord(w) | p-1 < q` is necessary.

The two-coordinate ring is the field F_(q^2), as 5 is a quadratic
nonresidue modulo an inert q. Write `f=3-w`, with conjugate `f'`,
and `w'` for the conjugate of w. Then `w*w'=5`,
`f*f'=-1`, and `w'/w=f^2` (the last identity also follows by
expanding `f^2=4-w` using `w^2=5w-5`). Consequently
`w^(q+1)=5`, `w^(q-1)=f^2`. Since 5 is nonsquare, so is w:
the field norm of a square must be a square. In a cyclic group
of order `q^2-1`, a nonsquare has the full two-adic part in its
order. Put `H=ord(w)`, `h_-=ord(5)`, `h_+=ord(f^2)`. These satisfy
`h_-=H/gcd(H,q+1)`, `h_+=H/gcd(H,q-1)`. The odd parts of q-1 and
q+1 are coprime and one has two-adic valuation 1. Therefore
`gcd(H,q+1)*gcd(H,q-1)=H` (the full two-adic part of H is that
of `(q-1)(q+1)`), yielding the exact factorization
`H=h_-*h_+`.

The replay uses a smallest-prime-factor table, strips prime divisors
from the two order bounds separately and recombines them. It checks
a deterministic subsample against direct stripping from `q^2-1`
for w itself. Every coefficient operation is exact: under the
explicit machine-integer guard the unreduced products and their
sums never leave the exact integer range.

Run `node verify_inert_order.js 5000000`. The screen covers 174,394
odd inert primes q<=5,000,000, including 914 direct-order control
checks. None has `H<q`. In particular **there is no distinct-prime
semiprime counterexample at r=5 with inert larger factor at most
5,000,000**. The smallest H/q observed is 8/3 at q=3, not a
claimed analytic bound. There is no implication for split larger
factors outside the smaller-factor barriers or for the full conjecture.
