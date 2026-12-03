# Central-quotient reduction for odd derived exponent three

For a finite connected cover of the four-cell ladder with odd class-two monodromy G of derived exponent 3, let J be a sheet stabilizer and Z=Z(G). Then the quotient action on Z-orbits is the regular action of V=G/(JZ), an elementary abelian 3-group of rank at most four. The theorem here settles **every rank-three and rank-four quotient profile and 127 of the 130 rank-two profiles**, at arbitrary sheet number and with no regularity assumption on the original cover. It also describes the remaining profiles.

## Central flattening

As in the [prior nonregular proof](../erdos-gyarfas-nonregular-class-two/PROOF.md), remove any Sylow 2-coordinate first. Work in a connected ladder component and use its faithful transitive action. A central element fixing a sheet fixes all sheets, so the action of Z is free. Since JZ contains Z and the quotient by Z is abelian, JZ is normal in G, and the Z-orbits on J\G are naturally the elements of G/(JZ). The quotient of the graph cover by the free central Z-action is a graph cover of the ladder, and the original graph is a regular Z-cover of it. Cubes in G belong to Z because [g³,h]=[g,h]³=1 in class two. Hence G/(JZ) has exponent 3 or is trivial, despite possibly unbounded orders of individual elements of G.

Normalize the four bottom voltages by making the top rail and rungs identity. The chosen voltages in V are represented by the columns of a full-row-rank matrix with four columns over F3, unique modulo choice of basis of V. The reduced row echelon representative specifies the quotient-cover graph up to relabeling sheets fiberwise. Gaussian subspace counts at ranks 0 through 4 are 1, 40, 130, 40, 1. Rank zero is immediate: the quotient is the ladder itself and the original cover is abelian.

## Why a subdivision chart finishes a profile

The replay supplies embedded uniform subdivisions in the quotient-cover graph at scale 4 or 8. Each source is K4, K3,3, the triangular prism, or K4 with one edge subdivided. Restrict the regular Z-cover to the subdivision and compress each lifted path into an edge, retaining its endpoint action. This is an abelian voltage cover of the source on each component. Therefore it has a simple dyadic cycle, using the [abelian small-base certificates](../erdos-gyarfas-abelian-prism-certificate/six-bases-proof.md) or [Cinna Davis’s Lean-checked subdivided tetrahedron theorem](https://itsdavis.com/solved-conjectures/results/erdos-gyarfas-abelian-covers/proof/). Returning to the original graph multiplies its length by the scale without violating simplicity, because the embedded paths have disjoint interiors. If a 2-primary sheet factor was removed initially, its lift multiplies by another power of two as before.

## Exact replay and remaining cases

Run node verify.js charts.json and compare REPLAY.log. Its checker reads each quotient vertex in base-three coordinates and verifies every target edge, branch location and interior phase, independently of the search. It verifies all 212 RREF profiles including explicitly listed unsupported profiles, using the Gaussian count to establish the complete roster. It verifies positive witnesses only; the unfilled profiles are not asserted to lack any of these subdivisions.

Exactly 43 profiles remain unfilled: all 40 rank-one profiles and three rank-two profiles. In the latter, up to change of basis in V the only nonzero columns are two independent vectors in adjacent bottom-chord positions. This leaves a much smaller low-dimensional part of the final exponent-three case. This is not an end-to-end Lean result, nor a claim about unrestricted nonregular class-two covers or the full conjecture.
