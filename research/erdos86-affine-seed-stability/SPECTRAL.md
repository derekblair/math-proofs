# A spectral-norm barrier for square-free hypercube constructions

A consequence of [the bounded-parity supersaturation theorem](PROOF.md)
is that every square-free hypercube construction of density
\(1/2+\varepsilon\) must use increasingly complicated edge
predicates, in Fourier algebra norm, in linearly many directions.
This is about normalized Fourier \(\ell^1\) norm on the vertex
bits other than the direction bit, not the adjacency matrix
operator norm. It is a restricted construction obstruction for
Erdős #86, not its resolution, a new unrestricted density
bound, or a Lean theorem.

**Theorem.** Fix \(M<\infty\) and \(\eta>0\).
In any square-free cube subgraph, at most \(C(M,\eta)\)
directions both retain at least \(1/2+\eta\) of their edges and
have Fourier algebra norm at most \(M\). In particular, if all
direction predicates in a sequence have uniformly bounded
Fourier algebra norm, the limsup edge density is at most one half.
More explicitly, for any fixed \(M\) and \(0<\varepsilon<1/2\),
every sufficiently large square-free cube subgraph of density
at least \(1/2+\varepsilon\) has at least \((\varepsilon/2)n\)
directions of algebra norm exceeding \(M\).

In fact the first assertion holds with the more general assumption
that each counted direction predicate is a Boolean function of
membership in at most \(k\) affine cosets, with no bound on the
codimensions. The [quantitative idempotent theorem of Green and
Sanders](https://annals.math.princeton.edu/2008/168-3/p09) gives
exactly such a representation for a Boolean function of algebra
norm at most \(M\); for the finite binary setting see also their
[small spectral norm paper](https://arxiv.org/abs/math/0605524).
A signed sum of coset indicators is a function of their membership
bits. The contribution here is the hypercube consequence, not a
new idempotent theorem.

### A gap between codimensions

Consider \(m\) dense directions, each equipped with at most \(k\)
coset tests. For a finite rank bound \(r\), let \(K_r,c_r\) be the
constants from the bounded-parity supersaturation proof in
PROOF.md: on \(m'\ge K_r\) dense directions, a description
using at most \(r\) parities in each direction has at least
\[
  \frac{c_r 2^{n-2}m'(m'-1)}{K_r(K_r-1)}
\]
full squares using just those directions. In this restricted
set of directions a deleted edge destroys at most \(m'-1\)
of those squares, so reaching a square-free subgraph
requires at least \(\sigma_r m'2^{n-1}\) deletions there,
where \(\sigma_r=c_r/(2K_r(K_r-1))>0\).
This restricted-direction denominator is important: it
does not shrink merely because \(m'\ll n\).

Choose \(2k+1\) successive integer intervals of codimensions
\([L_j,L_{j+1})\), starting at \(L_0=1\), with each new
\(L_{j+1}>L_j\) so large that
\[
     k2^{-L_{j+1}}<\min\left(\eta/2,\sigma_{kL_j}/2\right).
\]
These are finite constants depending on \(k,\eta\), chosen
before looking at the predicates or the cube dimension.
Each direction can contain a coset in at most \(k\) of
the intervals. By averaging, some interval is avoided by
at least half the dense directions; retain those directions.

For every retained predicate, keep all coset tests of
codimension less than \(L_j\), and replace all remaining
tests by false. The new predicate depends on at most
\(r=kL_j\) parities. It differs from the original only
on the union of the omitted cosets, of measure at most
\(k2^{-L_{j+1}}\), since the intermediate interval was
avoided. In particular it remains dense (above half).
If \(m'\) retained directions are at least \(K_r\) in
number, supersaturation would require at least
\(\sigma_r m'2^{n-1}\) deletions to recover a square-free
graph on these directions. But restoring all original
predicates changes fewer than half that many edges,
a contradiction. Hence
\(m<2\max_{j\le2k}K_{kL_j}\) (or this right-hand side plus
one if using weak integer rounding). This is the uniform
bound claimed.

Finally, density \(1/2+\varepsilon\) forces at least an
\(\varepsilon\) fraction of directions to have density
at least \(1/2+\varepsilon/2\), by averaging their maximum
possible density of one. Apply the uniform bound to the
directions whose norms are at most \(M\); all but a constant
number of these dense directions must exceed \(M\).
Taking \(n\) large proves the stated linear proportion.

The coset argument allows arbitrarily large individual
codimension. It does not assume a good bounded-parity
approximation at a prescribed error scale. The finite
gap is chosen first to make the approximation error
smaller than the corresponding supersaturation constant,
avoiding a circular dependence of rank on error.
No claim is made for small *approximate* spectral norm
alone, which is a different condition.
