# Odd-rank angular descent on regular metabelian cube covers

Let G be the finite metabelian deck group of a connected regular cover of the cube. If G has an elementary abelian quotient of rank at least three at any odd prime, the cover has a simple cycle of power-of-two length. In particular the cube cover conclusion holds whenever G has any odd p-group quotient of class at least three: those of rank at least three are covered here, and rank two is covered by the [short-core argument](../erdos-gyarfas-cube-short-core-localization/PROOF.md). As in the ladder and K3,3 cases, this removes the entire positive-sign odd-unipotent branch of a smallest metabelian counterexample on this base. The remaining finite scalar cases for the cube are not settled by this proof.

## Integer charts and bad planes

Label the eight cube sites and use the same starting tree as the short-core proof. The five remaining edges give standard gains in Z⁵. The exact replay verifies the six paths in each of 43 integer charts as embedded uniform subdivisions of K4. For each, collect the nonzero integer differences between distinct marked phase vectors at the same site and their primitive rational directions.

For a rank-three elementary quotient of the deck group, the five chord directions span F_p³, so their linear relations form a plane, namely a two-dimensional subspace of F_p⁵. An integer chart is injective in the marker if no same-site difference reduces to a vector in that plane, including zero. Because the routes already have exact integer endpoint identities, the marker endpoint identities follow automatically.

Select a few anchor charts with empty intersection of their sets of rational gap directions. If every chart fails for a rational plane, two distinct gap directions from different anchor charts must span that plane. The replay enumerates the resulting 2,051 rational candidates, normalizing their wedge coordinates, and for each finds a separating chart, one with no gap in that plane.

For the argument modulo p to differ, one gap might reduce to zero, two distinct anchor directions might become parallel, or one rationally separating chart for a candidate plane might acquire a gap in that plane. Divisors of difference contents, gcds of 2×2 minors of anchor pairs, and gcds of 3×3 minors comparing a candidate basis to its separating chart cover these three possibilities. If two rational anchor pairs span the same plane, they reduce to the same modular plane as long as they remain independent, since all of their mixed 3×3 minors vanish already over the integers. The residue-prime set computed this way is exactly {2,3,5,7}.

## Finite planes and pullback

At each of 3, 5 and 7, discard the charts with any zero modular gap, since they do not restrict possible failing planes. Again choose anchors with no common modular gap direction, and intersect the bad-plane constraints on the spans of pairs of anchor gaps. The remaining plane counts are 48, 41 and zero, respectively. The packet supplies an exact uniform length-eight K4 subdivision in each of these 89 finite markers. The verifier recomputes the plane roster and checks each embedding by modular row reduction; it does not use the discovery search.

For any odd prime and any rank-three quotient, one of the two packets therefore embeds a dyadic uniform subdivision of K4 in the marker cover. Pull it back to a connected component of the actual cover and suppress the uniform paths. Its deck group is a subgroup of G, hence metabelian. Apply the [metabelian tetrahedron theorem](../erdos-gyarfas-all-metabelian-regular-tetrahedron-covers/PROOF.md) and unsuppress the cycle. The path-length multiplier is a power of two.

Run `python verify.py` with the standard library. The quotient reduction and atlas are not formalized end to end in Lean.
