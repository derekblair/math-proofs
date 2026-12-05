# Sharpened contact and dispatch audit

In minimal bidegree (p,q), the cusp exponents of monomials are qi+pj,
where 0≤i≤p and 0≤j≤q. The largest is the unique 2pq; the next
largest is 2pq−min(p,q), since losing either exponent costs q or p.
If the normalized restriction is nonzero and is not a multiple of
the top monomial, its order is therefore at most
2pq−min(p,q), not merely 2pq−1. The top-only case is exactly the
exceptional case in the base recovery proof. In the gap-lift charge
replace the weaker axis discount there by
`κ=min(p,q)/(2pq)`: the contact-dominant long coordinate contributes
at most `(1−κ)L+κS=(1−2κ)L+κ(v−h)`, and the nonaxis size is still
bounded by `(v−h)/2`. For (3,4), the shrinkage is three orders
and κ=1/8. Larger high bidegrees use the old charge with denominator
at least 27, without requiring either sign condition.

The new code conservatively covers failures as follows. If neither the
favorable sign pattern nor its full endpoint swap is certified, combine
their negated guards in a disjunction and retain the old high failure
gate. In the nonminimal and the discounted minimal cases it is safe
to omit extra sign or old-failure guards: this only enlarges the set of
possible failures sent to the strict affine validator. In each
exceptional orientation the old high cost and the exact arithmetic
exceptional cost must **both** fail, because either complete recovery
can be chosen. Two affine rows expand the maximum in the exceptional
cost, with the proper sign guards for each orientation. Rows at a
boundary can be included in both cases. The other two (p,q)
orientations are unchanged.

Every listed recovery exponent in these branches is increasing in the
strip-height exponent; thus evaluating it at the existing certified
upper bound is conservative. The dimension-two cusp rewrite and the
known skew-moment and CRT backends are unchanged; the new proof applies
them on the stated branches only. The explicit primary comparisons
remain those in the previous same-model bound.
