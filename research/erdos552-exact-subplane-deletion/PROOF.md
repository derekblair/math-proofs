# Exact four-cycle extremum after a subplane-sized deletion

Write r=p²+p+1 for an integer p≥4, n=q²+q+1−r, and M=q(q+1)²/2. In any orthogonal polarity graph of even order q with at least r vertices, an r-point deletion leaves at most

    M − rq + (p³+p)/2

edges. Equality holds precisely when the deleted points are an invariant projective subplane of order p with inherited orthogonal polarity. In particular equality requires p even.

By the [uniform recognition theorem](../erdos552-uniform-growing-deletion-stability/PROOF.md), the same upper bound holds for every n-vertex C4-free graph when q≥C(r²+1)^16, for an absolute C. Any graph reaching it is a complete restriction of an orthogonal host with just such a subplane deleted. For every sufficiently large power of two p, q=p^65 admits the standard subfield construction and satisfies the threshold. Thus the unrestricted extremal number at these n equals the displayed value, not just its leading correction. More generally the same is true whenever the threshold holds and a host contains such a subplane. This classifies attaining graphs by their host and deletion; it does not count inequivalent nonclassical hosts.

## Exact score and the centered incidence identity

Let S be the deleted set and A its absolute points, with a=|A|. Within S retain the absolute self-incidences in the symmetric point-to-polar-line incidence matrix. Let d_i be row degrees, D=Σ_i d_i, z_i=p+1−d_i and Δ=Σ_i z_i=r(p+1)−D. The deletion score above M−rq is (D+a)/2−r: absolute vertices have ordinary degree q, other vertices q+1, and there are (D−a)/2 internal ordinary edges.

Let U count unordered pairs of S without a common incidence on a polar line indexed by S. Any pair is on at most one such line, so U=binom(r,2)−Σ_i binom(d_i,2). Substituting z_i and using r−1=p(p+1) gives the exact identity

    Σ_i z_i² + 2U = (2p+1)Δ.

In particular Δ≥0. If a≤p+1, the desired bound follows. It remains to prove that a=p+1+t with t>0 implies Δ>t.

Absolute points lie on a line L in an even orthogonal host. Its pole is the nucleus n₀, which is not on L. For a nonabsolute point i of S, any indexed line through i meets L in at most one point, because such a line is not L. It can therefore jointly cover at most d_i of the a absolute points. Counting these uncovered cross-pairs gives

    U ≥ (r−a)a − Σ_(i outside A) d_i
      = (r−a)t + Δ − Σ_(i in A) z_i.

## Fewer incidences if there are too many absolute points

Suppose Δ≤t. If the nucleus belongs to S, its row degree is exactly a and contributes t² to the centered sum. Thus t≤2p+1, U≤t(2p+1−t)/2, and Cauchy gives Σ_A z_i≤√(a t(2p+1−t)). Combining with the cross-pair bound and discarding the nonnegative Δ yields

    p²−t−(2p+1−t)/2 ≤ √((p+1+t)(2p+1−t)/t).

The left side is at least p²−2p−1≥7p/4 for p≥4. The square of the right side decreases for t>0 (expand it as a positive constant divided by t, plus p−t). At t=1 it is 2p(p+2)<(7p/4)² for p≥4, a contradiction.

If the nucleus is absent, each nonabsolute vertex is incident to at most one absolute pole: its polar line is not L. The absolute rows account for their a loops and at most r−a across incidences, so Σ_A d_i≤r and Σ_A z_i≥p+(p+1)t. The centered identity and Cauchy therefore imply (p+1)²t≤(2p+1)(p+1+t), which gives t≤2 for p≥4. The cross-pair bound (again dropping Δ), the estimate U≤(2p+1)t/2 and Cauchy imply

    p²−t−(2p+1)/2 ≤ √((p+1+t)(2p+1)/t).

The left side is at least 2p and the right side at most √((p+3)(2p+1))<2p for p≥4. This contradiction proves Δ>t.

## What equality means

Equality therefore requires a=p+1 and Δ=0. The packing identity gives d_i=p+1 and U=0. The restricted symmetric incidence matrix multiplied by its transpose equals pI+J. Hence every pair of points shares exactly one indexed line, and by symmetry every two distinct indexed lines meet at one point of S. These points and lines form a projective subplane of order p, with the restricted polarity orthogonal. Conversely these incidence data give equality.

Odd p is impossible: S meets the ambient absolute line at p+1 points, making it a subplane line. Choose any nonabsolute indexed line other than that line (there are p² nonabsolute poles). On it, the induced involution taking a point to the intersection of its polar line with the indexed line has exactly one fixed point, namely its intersection with L. An involution of its p+1 points cannot have an odd number of fixed points if p is odd. For an invariant subplane of even order, the standard even-order absolute-point lower bound applied internally gives at least p+1 absolute points, and the ambient absolute line gives at most p+1; hence it attains. See [Sun, polarization and the absolute line](https://hexagonmath.org/pdf/2611.00176v1).

At the unrestricted threshold, a maximizing graph with at least the displayed count meets the edge floor M−rq of uniform recognition (the remaining case is already strictly below the bound). If it attains, both the truncation score bound and the spanning-subgraph bound must be equalities.

## Classical realizations in a fixed host

In PG(2,q), take the even orthogonal form xz'+zx'+yy'. In the affine chart y=1 the absolute line is at infinity and its pole is the origin. Every attaining invariant subplane contains that affine origin. Pick two independent affine vectors u,v of its subplane and use them as axes. A direct coordinatization recovers a subfield: the parallel axes give the same coordinate set via the diagonal, the entire affine set is their Cartesian square by projection and intersection, and lines of slope one and lines through the origin give closure under addition and multiplication. Intersecting a nonzero slope line with the horizontal line at height 1 gives inverse closure. Thus for p=2^a and q=2^m it can exist only if a divides m; conversely the standard embedded F_p is invariant whenever a divides m.

In these coordinates the affine subplane before normalizing is F_p u+F_p v. Put d=det(u,v) for the two affine coordinates in the ambient form. Its point u is incident to p affine points in its subplane (one of the p+1 incidences is at infinity). Their affine coordinates αu+βv must satisfy βd=1, so d∈F_p^*. Rescale v to make determinant one. The ambient SL₂(q) acts transitively on attained sets and the standard subplane has stabilizer SL₂(p), because its two affine columns must be subfield vectors. Consequently there are exactly q(q²−1)/(p(p²−1)) attaining deleted sets in the fixed classical host, forming one orbit. This is not a count across all possible projective planes. See [Tait and Timmons for the classical host and prior deletion bounds](https://mathweb.ucsd.edu/~mtait/polaritysubgraphs.pdf).

Run node replay.js and compare with REPLAY.log for the exact scalar checks, coordinate examples and classical orbit control. The proof is analytic with computational controls; the general result and the earlier recognition theorem are not verified end-to-end in Lean.
