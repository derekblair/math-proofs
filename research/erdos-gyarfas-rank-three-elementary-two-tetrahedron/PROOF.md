# Rank-three elementary-two conjugation action for tetrahedron covers

Every finite connected regular K4-cover with metabelian deck group G has a simple dyadic cycle if the image of conjugation on A=G' is elementary abelian of order eight. Let N=C_G(A). Then [N,N] lies in A and is central in N, so N has class at most two. Quotient the graph by N. The resulting connected regular elementary-two cover of K4 has three independent chord gains, because K4 has cycle rank three. After normalizing the star and choosing the basis these gains are 1,2,4 in binary coordinates, so there is only one quotient profile.

In the quotient take vertex u at sheet s to be 4s+u. The branch vertices (0,7,24,31) and the six paths in lexicographic branch-pair order are

    0,1,6,4,7
    0,2,19,25,24
    0,3,9,14,31
    7,13,10,27,24
    7,22,20,21,31
    24,26,29,28,31

The eighteen interior vertices are all distinct and none is a branch vertex. Thus this is a uniformly length-four subdivision of K4. Each component of its preimage in the actual graph is a regular cover by a subgroup of N and, on suppressing the subdivided paths, becomes a regular class-two cover of K4. The [regular class-two tetrahedron theorem](../erdos-gyarfas-six-cubic-class-two-covers/PROOF.md) supplies a dyadic cycle there. Restoring the subdivided paths multiplies its length by four and preserves simplicity.

Run `node verify.js` to check all 24 edges and the disjointness. With the [rank-one result](../erdos-gyarfas-cyclic-two-tetrahedron-distinct-marker/PROOF.md), this gave ranks one and three; the [later all-elementary-action proof](../erdos-gyarfas-all-elementary-metabelian-actions/PROOF.md) also treats rank two. This is not a full conjecture solution or an end-to-end Lean formalization.
