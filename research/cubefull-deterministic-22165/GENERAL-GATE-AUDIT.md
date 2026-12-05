# Branch and specialization audit for the uniform-deficit dispatcher

The underlying representation and allowed recovered squarefree classes
are EXACTLY those in CLASS-GATE-AUDIT.md. The selected original orders
are (3,4), (3,5), and (4,5); the only transposed order is (5,4).
No class-3 recovered base, class-3 squarefree assumption, or altered
minimal-cusp branch is introduced.

Write d=2pq. High excesses are qi+pj for i,j nonnegative. The excesses
strictly between zero and p+q are p, q, and 2p, attained uniquely at
(i,j)=(0,1),(1,0),(0,2), respectively. For p=3 the transposed degree
d+q is not isolated, so an ordinary fallback with denominator d+q
is included for all remaining degrees at or above that value. The
extra d+p+q fallback and d+2p quadratic branch for p=3 can be redundant
but are valid. For (4,5), all three small nonminimal types are isolated
and the remaining degree is at least d+p+q.

Only the *original* order degree d+p receives the new near-contact
continuations: normalized deficit 0 uses the pinned full-contact
rule; exact deficit p uses NEAR-ENHANCEMENT.md; q <= deficit < pq
uses WEIGHTED-RESULTANT.md with direct scan of b_p; and deficit
>= pq uses the indicated conservative contact discount alone. These
are exhaustive because q is the next possible deficit after p.
The original-order quadratic d+2p uses THIRD-SHAPE.md.
The (4,5) transpose retains its two-shape corrected rule from
TWO-SHAPES.md, with no new nonfull recovery requirement.

The original order chooses the endpoint by the p-axis sign, so
a_q is the q-base on that endpoint, b_p and b_q lie on its opposite,
and the held a_r is on its endpoint. The safe transpose instead
uses the original q-axis sign, and switches p and q in these roles.
After switching endpoints, one simply uses the opposite signed unit
gap; the arithmetic explicitly accepts both signs. Each recovered
squarefree divisor branch has the gate log_X(a_w)<R. For branches
requiring a_r factoring, log_X(a_r)<=f and the common-overhead gate
f+h<R suffices, as in the pinned sieve model. Exact weighted
resultants require no new divisor factoring.

The nonzero specialization check is not genericity: its unique
largest-deficit slot remains a nonzero monomial after fixing positive
a_q and b_p, and the gap-correction terms have lower weights. The
fixed signed-gap polynomial is irreducible by Eisenstein at a simple
nonzero root of V*b_q^q+sigma in the complex polynomial ring; because
weighted degree is additive, its weight pq cannot divide the smaller
weight of this nonzero specialized polynomial. The elimination
resultant is therefore provably nonzero. The exact determinant
and fixed-degree root controls in control-weighted-resultant.py test
this step, but the argument rather than the finite controls establishes
it for arbitrary in-model integer inputs.
