# A parity obstruction to exactly one fixed color

Suppose a one-factorization of K_(2m) admits a fixed-point-free vertex
involution τ fixing exactly one factor. Label its vertex pairs
`(i,0),(i,1)`, with τ flipping the second coordinate. Then
`binom(m,2)` is even. In particular exactly one fixed color is impossible
on K12, since the six blocks give 15 unordered pairs.

Every transposition edge is fixed setwise by τ, so the unique matching
containing it is also fixed by τ; all transposition edges belong to the
one fixed factor. The remaining 2m−2 factors are paired by τ. Choose one
matching from each of these m−1 pairs.

Between any two distinct vertex blocks the four edges form two orbits
under τ. The two edges in each orbit lie in transposed distinct
matchings: if both lay in one matching, τ would fix that matching
because it would otherwise share an edge with its translate. Thus each
orbit contributes exactly one edge to the chosen matchings. One orbit
has equal endpoint bits and the other has unequal endpoint bits. The
total XOR of the endpoint-bit XORs of all chosen edges is therefore
`binom(m,2) mod 2`.

But within any chosen matching every vertex is an endpoint exactly once,
so the XOR of all endpoint bits is m modulo two. Across the m−1 chosen
matchings the same total is m(m−1) modulo two, namely zero. This gives
the necessary parity condition. The argument does not use the
semibiplane model, any rooted search, or a bound on the automorphism group.
