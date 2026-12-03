# Ten degree-81 three-primary Petersen-cover families

**Theorem (exact computer-assisted).** A connected 81-sheet Petersen cover with 3-group monodromy contains a simple dyadic cycle whenever its first cyclic three-cover factor is any of representatives **0, 2, 3, 4, 5, 6, 7, 8, 9 or 10** of the [13-class list](../erdos-gyarfas-petersen-nine-sheet-three-primary/PROOF.md). Any isomorphic first factor, allowing relabeling of the Petersen graph, gives the same result.

Refine the subgroup chain above the first factor into three cyclic three-cover steps. This uses the index-three normality of maximal subgroups in finite 3-groups and also applies to nonregular total covers. We make a reusable atlas for the first-stage graphs that contain a doubled square, then check only two small residual rosters.

## The local atlas

An embedded doubled square of scale 4 consists of two disjoint 8-cycles joined at opposite vertices by disjoint paths of positive lengths ℓ and 8−ℓ. Normalize its next cyclic-three-cover voltage on a spanning tree of the compact four-vertex graph: there are three chord coordinates. If all three vanish, an isomorphic copy of the doubled square lies in the next graph, and the [two-lift theorem](../erdos-gyarfas-petersen-degree27-doubled-square/PROOF.md) applies for the last two stages.

For the nonzero options, quotient by simultaneous sign. The verifier reconstructs each 12-vertex weighted first lift of the compact gadget. Sixteen such lifts contain verified subdivisions of a six-vertex, nine-edge weighted core; checking a supplied weighted graph isomorphism extends these to 79 local options across connector splits. Every compact rank-four core is verified for two further cyclic lifts using the [rank-four exact replay](../erdos-gyarfas-petersen-degree81-rank4-holdouts/PROOF.md) method. It checks the simple dyadic circuits with zero voltage using exact bitmaps, and checks 35,906 explicit residual circuits by their ordered edges, with no search oracle. Two additional equal-split options contain a doubled square at twice the scale, checked directly against the actual cubic lift. Including zero and both signs gives 23, 25, 23, 27, 23, 25, 23 of 27 local assignments for connector starts ℓ = 1 through 7.

The weighted subdivisions are safe to lift: a subdivided path determines the composed sheet transition in both directions, independently of other paths; lifting the compact weighted graph and then expanding gives the same graph as lifting the original subdivision. A simple weighted circuit therefore gives a simple cycle of the same total length after expansion.

## Global coverage

Each chart induces three signed forms on the 16 free voltages of the 30-vertex first-stage graph. Check the charts by literal adjacency and disjointness. For each, take the complement of the local forbidden combinations with exact bitmaps, and union the sufficient sets. These charts leave no uncovered assignments for eight first-stage families. The two residual rosters are:

| Representative | Uncovered raw assignments | Signed orbit representatives | Verified disposition |
| --- | ---: | ---: | --- |
| 0 | 2 | 1 | Weighted rank-five core, 28 residual circuits |
| 8 | 900 | 35 | 24 standard doubled squares at scale 4, 11 at scale 8 |

The supplied first-stage permutations are checked as actual graph automorphisms, then their action on the normalized voltages is computed by pullback on fundamental circuits. Each orbit representative's 90-vertex graph is rebuilt. The rank-five exceptional graph is checked by the same exact procedure as the rank-four cores. This does not use a claim that the ordinary doubled-square test exhausts all possible embedded subgraphs.

Run `python verify.py` for the standalone exact replay. No Lean result is asserted for this packet. Representatives **1, 11 and 12**, all lacking the initial standard doubled-square chart, remain outside the theorem. Neither all degree-81 three-primary covers nor the full Erdős–Gyárfás conjecture is settled here.
