# Full-rank abelianized covers beyond metabelian deck groups

Let B be K4 or the four-square ladder, and let r be its cycle rank, respectively 3 or 4. Suppose a finite connected regular cover of B has deck group G whose derived group G' is metabelian or nilpotent. Suppose, in addition, that the abelianization G/G' has full generator rank r, or equivalently has an elementary abelian quotient of rank r at some prime. Then the cover has a simple cycle of power-of-two length. In particular, the metabelian hypothesis on G itself can be dropped in this full-rank range; when G' is metabelian the derived length of G may be three. This does not cover every solvable deck or settle unrestricted Erdős–Gyárfás.

The same conclusion, without an abelian-rank hypothesis, holds whenever G'' is a 2-group: the quotient by G'' is metabelian, and the length of a simple cycle below is multiplied on lifting by the order of a return element in the normal 2-group. Thus this elementary extra corollary also applies to both bases.

## Integer charts, not just charts closing modulo m

Normalize a spanning tree and label the r remaining directed gains by the standard directions of Z^r. The six explicitly saved paths form a uniform subdivision of K4 in this free-abelian cover. For K4 their common length is 8, and for the ladder it is 16. In each case the verifier reconstructs all branch vertices and interiors as exact integer phase vectors and checks the path endpoint identities **over the integers**. Every difference of phase vectors at two different marked vertices over the same base site has coordinate gcd either 1 or 2. Thus reducing modulo any m≥3 preserves their distinctness.

Write H=G/G'. The normalized gains generate H, so the map Z^r→H from the r standard basis vectors is surjective. If H maps onto C_m^r, the r projected gains give a basis of C_m^r: the resulting endomorphism of the finite free module is surjective and hence invertible. The integer identities therefore make the same six paths close in the actual H-cover, and the finite projection to C_m^r proves that no two of their marked vertices collide there. It would not be enough to know only that the paths close in the test group C_m^r.

## Full rank in characteristic two without exponent-two assumptions

If the full group H equals C₂^r, use the exact finite charts already available in the elementary-two case. The replay checks 22 distinct marked sites for K4 and 46 for the ladder. Closure modulo two is enough in this subcase because the marker is the entire abelianization.

Suppose instead that H merely has a quotient C₂^r but is not itself elementary two. Let g_i be the actual normalized gains in H. The independent reductions modulo two separate every marked phase difference with at least one odd coordinate. At least one gain has 2g_i≠0, since the gains generate H. The new charts below have exact integer endpoints, and only the marked phase differences with all coordinates even need further separation. The verifier lists their half-vectors up to simultaneous negation.

* On the ladder there is a chart with only half-vector e₁ and another with only e₃. Horizontal reflection swaps e₁,e₄ and e₂,e₃ up to sign, giving a chart with only e_i for each i. Choose i with 2g_i≠0.
* On K4 there is a chart whose even half-vectors are e₁,e₂ up to signs. If 2g_i and 2g_j are nonzero for two different gains, permute the three leaves of the spanning star to carry these two directions to i,j. The action permutes all three non-tree chords up to orientations. If exactly one 2g_i is nonzero, use the chart with half-vectors e₁ and (1,−1,1), carrying e₁ to i. The latter vector has coefficient ±1 in all three coordinates, so its doubled image is also nonzero.

Thus every case of full rank modulo two is covered, including mixed exponent or additional odd-order factors of H. The rank formulation follows by the primary decomposition of a finite abelian group: its minimal generator count is the maximum dimension of its reductions modulo a prime, and is at most the number r of normalized gains.

## Transfer to the original cover

In the abelianized cover just constructed, restrict to the uniform subdivision. Take any connected component of its preimage in the original cover. The preimage covers the subdivision regularly with finite deck group a subgroup of G', because the original cover projects to its abelianized cover with kernel G'. After suppressing all uniform degree-two paths in the subdivision, the preimage gives a regular K4 cover with that subgroup as deck group. It is metabelian or nilpotent as a subgroup of G', respectively. Apply the [finite metabelian tetrahedron theorem](../erdos-gyarfas-all-metabelian-regular-tetrahedron-covers/PROOF.md) or the [finite nilpotent tetrahedron theorem](../erdos-gyarfas-k4-all-finite-nilpotent/PROOF.md). Unsuppressing multiplies the length by the common dyadic length and preserves simplicity.

For the separate G''-is-a-2-group corollary use the metabelian theorem on [K4](../erdos-gyarfas-all-metabelian-regular-tetrahedron-covers/PROOF.md) or [the ladder](../erdos-gyarfas-all-metabelian-regular-ladder-covers/PROOF.md). A cycle of length d in the quotient cover has return gain k in G''. Successive traversals give distinct preimages over each fixed base phase until k returns to 1, hence a simple cycle of length d·ord(k).

Run `python verify.py` with the standard library. The proof uses exact integer and finite markers; the extension is not formalized end to end in Lean.

For a concrete nonmetabelian family, take G=S₄×C₂^(r−1). The group S₄ is generated by a transposition and a suitably chosen 4-cycle (for example (12) and (1234)). Pair their gains with 0 and the first basis direction, respectively, in C₂^(r−1), and choose the remaining gains as the remaining central directions. The subgroup generated by these gains projects onto S₄; its commutator therefore contains A₄×1, since the second factor is central. Its images generate the full elementary abelian abelianization, so it equals G. The derived group A₄ is metabelian but not abelian, as required.
