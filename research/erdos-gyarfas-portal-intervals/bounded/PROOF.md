# A bounded-type obstruction for a genuine two-port tile chain

Write D={4,8,16,...}. This note gives a uniform deterministic obstruction for a class of arbitrarily long articulated exteriors, not a proof that all exteriors are bounded type.

## Graph hypotheses and the actual parity controls

Let K be a connected dyadic-free two-pole in the established minimal-counterexample setup. Its only degree-two vertices are its two exterior portals; all other degrees are at least three. As in the two-low-joint structure theorem in [PR #233](https://github.com/derekblair/math-proofs/pull/233), K is a linear chain of nonbridge two-connected tiles. Every tile has two distinct designated portals of degree two within the tile and no other degree below three. Consecutive tiles are either fused at one portal or joined at separate portals by one bridge. The first and last portals are the exterior portals. Each tile is nonbipartite: otherwise its total deficit two permits the strict smaller-graph bipartite repair. Degree and order conclusions here use unrestricted minimality; no preservation of a cubic subclass is asserted.

For a tile T let P be the finite set of actual simple path lengths between its designated portals u,v. In a nonbipartite two-connected tile there are two such paths of different parity. Indeed choose an odd cycle Q. Attach an artificial source to u,v and an artificial sink to every vertex in Q. Deleting any one original vertex leaves T connected and at least one source neighbor and at least two sink neighbors. By vertex Menger, two internally disjoint source-to-sink paths exist. Truncate their original portions at the first vertex on Q. These are mutually disjoint tails from u,v, have distinct endpoints on Q and have no internal vertex in Q; a tail is trivial if its start lies on Q. Their union with either of the complementary arcs of Q gives two simple u–v paths of opposite parity.

Moreover [Gao–Huo–Liu–Ma, Theorem 1.2, k=2](https://arxiv.org/html/1904.08126) applies precisely because T is two-connected and every vertex other than u,v has degree ≥3. It supplies two actual u–v path lengths differing by 1 or 2. Together with the opposite parity paths, this implies gcd{r−p:r∈P}=1 for p=min P: differences of path lengths generate the same ideal as all r−p. These two conclusions do not assert that all possible lengths are consecutive.

The whole chain's portal spectrum is exactly the sum of the individual actual tile spectra plus e, the number of bridge seams. The choices are independent because successive tiles share at most their designated fused portal, nonconsecutive tiles do not meet, and every bridge contributes one edge. Concatenating chosen paths is therefore simple. Conversely, any simple chain-terminal path must traverse all seams and each tile through its designated portals. In applications assume an actual external path of length s between the chain terminals, with interior outside the whole chain. It closes every chain path to a simple cycle of length l+s. In the disconnected four-joint hexagon case take any actual single-excursion scaffold path; in particular s=4 for same-side, s=3 for matched, or s=5 for unmatched is possible, from the earlier exact table. No no-(D+1)-derived, nonactual connector is needed.

## Elementary interval padding for repetitions

Set q=max P, M=q−p≥1, and C=(M−1)M. Then for k≥max(1,2(M−1)),

    [kp+C, kq−C] ∩ Z ⊆ kP.

To prove this, let A=P−p (contains 0 and M and has gcd one). For every residue r mod M there is an additive representation z_r as a sum of elements of A with at most M−1 terms: the directed residue graph with moves +a for a∈A reaches every residue, because the generated subset of the finite cyclic group is both a monoid and a subgroup and gcd(A)=1. A shortest residue walk visits no vertex twice. Its representative satisfies z_r≤(M−1)M. For an integer b∈[C,kM−C] of residue r, append (b−z_r)/M copies of M, a nonnegative integer. The total number of terms is at most (M−1)+b/M≤k. Pad by zeros. Shifting back proves the inclusion, and the interval exists under the stated threshold. This elementary estimate suffices; no asymptotic density theorem is invoked.

For k identical two-pole tiles (isomorphism sufficient, equality of their actual portal-length sets also sufficient), combining with an old external s-path produces every integer cycle length in [L,U], where L=kp+e+s+C and U=kq+e+s−C. For L≥4 there is a dyadic integer in [L,U] if U≥2L−1: the smallest power of two at least L is at most 2L−1. Since e≤k−1, a sufficient condition is

    k(q−2p−1) ≥ s+3C−2.

Thus if q≥2p+2 then there is an explicit absolute bound, depending on the tile and s, on the number of copies in such a chain. Any order and orientation of these copies works. This is an actual simple-cycle construction.

## Finite heterogeneous families, with rare types accounted for

Suppose the tiles come from a fixed finite family of portal spectra P_i. Let k_i be the multiplicity, p_i/q_i the extrema, M_i=q_i−p_i, C_i=M_i(M_i−1), T_i=max(1,2(M_i−1)), and I={i:k_i≥T_i}. For rare types use just a shortest portal path, and write B=∑_{i∉I}k_ip_i. Then the produced interval of old cycle lengths is

    L = B+e+s + ∑_{i∈I}(k_ip_i+C_i),
    U = B+e+s + ∑_{i∈I}(k_iq_i−C_i).

Every integer between L and U occurs, by the elementary padding and addition of integer intervals. A directly checkable sufficient condition for contradiction is

    ∑_{i∈I} k_i(q_i−2p_i) ≥ B+e+s+3∑_{i∈I}C_i−1,

assuming L≥4. In particular, suppose q_i≥2p_i+2 for every type. Let R=∑(T_i−1), E=∑(T_i−1)(p_i+1), C*=∑C_i, and k=∑k_i. Since rare multiplicities contribute at most R tiles and excess ∑_{rare}k_i(p_i+1)≤E, and e≤k−1, it suffices that

    k ≥ R+E+s+3C*−2.

An externally specified s-path is always used with literal vertex disjointness, and a bridge seam is counted as one, not as a fused identification. The statement remains useful with some types of poorer extrema if the directly checkable inequality still holds.

## Adjacent portals: when the ratio holds, and when it cannot be assumed

If the two designated portals of a tile are adjacent, then p=1 and q≥4. To see this, any two edges in a two-connected graph lie on a common simple cycle. For two different edges subdivide each once, preserving two-connectivity, and apply vertex Menger to the two new vertices to find a cycle through both. Removing the subdivisions gives the desired old cycle. If all u–v paths had length at most three, every cycle through the edge uv would have length at most four. C4-freeness then leaves only triangles, and there is at most one triangle through uv since two common neighbors of u,v would form a C4. Each edge of the tile must occur on that same triangle, which leaves the third triangle vertex with degree two, forbidden. Hence q≥4=2p+2, as required. Thus each fixed finite family of adjacent-portal tiles satisfies the extremal-ratio condition automatically. In particular, for a fixed bound on the individual tile orders, there are finitely many marked tile types, so any chain entirely of adjacent-portal tiles has bounded length.

The adjacency premise is not automatic. The actual exterior portal pair of a one-tile disconnected component has distance at least three. In a multi-tile chain a portal at a fused seam has degree four in the exterior; one at an ordinary bridge seam has degree three in the exterior; either outermost low joint has degree two in the exterior, restored to degree three by its original scaffold edge. A tile flanked by two fused seams therefore cannot have adjacent portals in an order-then-edge minimal G: that would be an edge between two vertices of degree at least four, deletable. A mixed bridge/fusion tile or bridge-only tile may have no analogous high-high objection; this note does not claim existence in a true counterexample.

For a disconnected exterior component, only its two outer ports attach outside. Consequently tiles may be permuted/reversed, with the same number of bridge seams, preserving the terminal-sum spectrum and all local cycle lengths. If the component contains at least two fusions, any marked tile could be flanked by two fusions in an order/edge-preserving replacement, so no tile can have adjacent portals in this specific subcase. This reasoning is not automatic for a connected F with two low joints but additional high scaffold joints: their actual shifted linkage spectra may change when moving tiles. It also does not assert q≥2p+2 for nonadjacent ports. Nor is a bound on the sizes/types of the original tiles automatic. Even the existence of bounded-type chains with unboundedly many tiles is not assumed. These are limitations of this reduction, not a purported full articulation elimination.
