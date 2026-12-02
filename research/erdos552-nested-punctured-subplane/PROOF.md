# Exact nearby four-cycle-free orders via a second polarity recognition

For an even integer p, write N_p=p²+p+1, M_p=p(p+1)²/2 and F_p=(p³+p)/2. Let s≥1 and r=N_p−s. For p≥C(s+1)^32, with an absolute C, an r-point deletion from an even orthogonal polarity graph of order q leaves at most

    M_q − rq + F_p − sp + ex(s,C4)

edges. By the [outer uniform stability theorem](../erdos552-uniform-growing-deletion-stability/PROOF.md) the same bound holds for every C4-free graph at the corresponding order q²+q+1−r when q≥C'(r²+1)^16. A matching example exists whenever the outer polarity has an invariant orthogonal order-p subplane containing an s-set attaining ex(s,C4). In particular there are 21 exact fixed punctures on a common outer family, and a doubly growing exact family described below. This extends the [subplane-sized case](../erdos552-exact-subplane-deletion/PROOF.md).

## The outer absolute-line count

Let S be the deleted set and a the number of ambient absolute points it contains. Retain its absolute loops in its restricted incidence matrix, writing d_i for degrees, D for their sum, and z_i=p+1−d_i. Let Δ=Σz_i, t=a−p−1, and U count unordered pairs of S with no common polar line indexed by S. The deletion gain is (D+a)/2−r. We may suppose it is at least F_p−sp; otherwise the desired bound holds already. Substitution gives Δ≤t+s(p+1). Counting pairs and counting uncovered cross-pairs with an absolute endpoint yield

    Σ z_i² + 2U = (2p+1)Δ−rs
    U ≥ (r−a)t+Δ−Σ_(i absolute) z_i.

The second formula holds because any indexed line through an off-line point hits the absolute line at most once. In particular, Δ≥0. Set K=(2p+1)t+s(p²+2p+s), so Σz_i²+2U≤K.

We show a≤p+1+8s throughout p≥256, 1≤s≤p. For t≤0 there is nothing to show. For t>0, K≤3pt+2sp². If the nucleus is in S, its row degree is a and t²≤K, hence t≤3p+p√(2s)≤p²/4. If the nucleus is absent, the absolute rows have total degree at most r (their own loops and at most one absolute incidence per nonabsolute point). Their centered sum is at least (p+1)t. When t≥p, Cauchy and a≤3t give p²t/3≤K and hence t≤12s≤p²/4. For t<p the same preliminary bound is immediate.

Now r−a=p²−s−t≥p²/2. The cross-pair inequality, U≤K/2, Δ≥0 and Cauchy–AM-GM Σ_absolute z_i≤√(aK)≤(a+K)/2 give

    (p²/2−3p−1/2)t ≤ 2sp²+(p+1)/2.

For p≥256 and s≥1 this yields t≤8s. This proves the claimed bound uniformly and does not assume the outer host is classical.

## Apply stability to the deleted set itself

The ordinary induced graph on S has (D−a)/2 edges, so its edge count is at least F_p−sp+r−a≥M_p−sp−9s. It is C4-free. For s=1, [Sun's one-point stability theorem](https://hexagonmath.org/pdf/2611.00176v1) applies at budget 9. For s≥2, the uniform stability theorem with budget 9s and order-p parameter applies under p≥C(s+1)^32. In either case, the induced graph on S is a spanning subgraph of an orthogonal order-p polarity graph with some s-set T deleted. Call the full retained inner restriction H. At most 9s+binom(s,2) of its edges are absent from S: H has at most M_p−sp+binom(s,2) since ordinary degrees in the full host are at least p.

The outer absolute points of S are independent and occur in no ordinary triangle. In the inner full host each nonabsolute other than the nucleus lies in p/2 incident triangles with disjoint neighbor-pairs: the polarity involution on its polar line matches the nonabsolute neighbors (the line has one absolute point). Removing s vertices and at most 9s+binom(s,2) edges cannot destroy all these triangles at any retained such vertex, because a single deleted vertex or edge destroys at most one of the incident triangles. Thus the outer absolute points of S are among the retained inner absolute points, possibly also the retained inner nucleus. The latter, when retained, still has at least one absolute neighbor in the actual graph S: it originally has p+1, and s plus the edge budget is smaller than p+1. Independence allows it to substitute for a missed inner absolute point but not increase the count. Therefore a≤a_H where a_H is the number of retained inner absolutes.

The gain is e(S)+a−r≤e(H)+a_H−r. The latter statistic in the full order-p plane is M_p−p²=F_p. Deleting a point reduces it by p before restoring the contribution from internal edges of the deleted set, irrespective of whether the point is absolute. Consequently

    e(H)+a_H−r = F_p−sp+e(T) ≤ F_p−sp+ex(s,C4).

Equality for the unrestricted graph forces the complete outer restriction, the full inner restriction H on S, an extremal T, and agreement in cardinality of the two absolute marks. This identifies the inner host abstractly; it does not assert that every extremizer extends from an actual embedded subplane of the outer host.

## Attainment

For p a sufficiently large power of four and q=p^65, embed the classical polarity planes of orders 4 and p in the outer one of order q. In the order-four plane the exact internal maxima for s=1,…,21 coincide with the unrestricted values of [Clapham, Flockhart and Sheehan](https://onlinelibrary.wiley.com/doi/10.1002/jgt.3190130107):

    0,1,3,4,6,7,9,11,13,16,18,21,24,27,30,33,36,39,42,46,50.

The bundled replay enumerates all 2^21−1 nonempty point sets and records a maximizing set at each size. Keep that s-set T, and delete the rest of the order-p subplane from the outer host. Combining the unrestricted upper and this construction gives exact extremal numbers at all 21 punctures.

For a growing puncture, take b a sufficiently large power of two, p=b^65, q=p^65, and s=b²+b+1. By [Füredi's even-order theorem](https://kam.mff.cuni.cz/~chvatal/Fur83), ex(s,C4)=M_b. The nested classical subplane of order b realizes that inner optimum, proving the exact value M_q−rq+F_p−sp+M_b in this doubly growing family. Here both recognition thresholds hold for sufficiently large b.

Run node replay.js and compare REPLAY.log. The two-level classification is analytic with computational controls. It is not yet formalized in Lean and does not give a formula for every graph order.
