# An exact length-64 witness

The finite covers constructed in the [short-cycle exclusion](PROOF.md) have **least dyadic cycle length exactly 64**, for every prism with at least six columns.

Take three consecutive columns and omit the adjacent external edges; this is the two-cell ladder \(P_3\square K_2\). Use the rungs and the top rail as its spanning tree. The two bottom rail edges are independent generators in the universal class-two cover. Splice a 28-cycle with a translate of a 38-cycle along one shared edge. The resulting 64-step base word is embedded literally in the verifier, so the claim does not rely on an unverified claim about the splicing search. The verifier checks each base edge, exact closure, and all 64 distinct lifted vertices both integrally and modulo 67.

The verifier uses the full tensor coordinates \(Z_{ij}\), rather than just \(i>j\). For its generators, the diagonal obeys \(Z_{ii}=\binom{x_i}{2}\), and \(Z_{ij}+Z_{ji}=x_i x_j\) for distinct indices, by direct induction on signed generator steps. Hence the additional coordinates are determined by the exponent coordinates and the lower triangle. The same identities are valid modulo 67 since 2 is invertible. Literal distinctness in the tensor calculation is thus literal distinctness in the class-two group used for the cover.

A spanning tree of this two-cell ladder extends to a spanning tree of any containing prism, so its two class-two generators are a basis subset, including after reduction modulo 67. In the constant-sheet construction they are the generators of two distinct consecutive seam colors, also a basis subset. Consequently the same cycle survives in every displayed cover. This is an assertion about the constructed covers, not all class-two covers, and is not a statement about the existence of dyadic cycles of arbitrary length in all cubic graphs.

Replay: node witness64.js. It verifies 64 distinct vertices and zero gain in each arithmetic model; all exact prefix coordinates lie in [-3,3].
