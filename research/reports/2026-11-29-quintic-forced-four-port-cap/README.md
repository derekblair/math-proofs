# A quintic five-port cap that forces four Hamilton crossings

**Scoped result.** There is a simple 5-regular, 5-vertex-connected Hamiltonian graph with a minimum five-edge cut that every Hamilton cycle crosses in exactly four edges. More strongly, each half is a five-port cap that supports all 15 four-port pairing states and no two-port state.

This is a useful boundary condition for the open [Thomassen–Zamfirescu question](https://arxiv.org/abs/2104.06347) about an infinite family of 5-regular, 5-vertex-connected Hamiltonian graphs with uniformly bounded positive Hamilton counts. It does **not** give such a family. The underlying non-Hamiltonian graph uses the classical [Meredith extension and Petersen construction](https://doi.org/10.1017/S0004972700007589); the claim here is the exact routing profile after cutting one vertex.

## A 5-connected, non-Hamiltonian parent

Use the Petersen graph with outer pentagon 0,1,2,3,4, inner star pentagon on 5,…,9 with steps of two modulo five, and spokes i–(5+i). Double each of the ten edges of the two pentagons; leave the spokes single. The resulting multigraph is 5-regular and 5-edge-connected. The Lean and Python artifacts verify every nontrivial cut, non-Hamiltonicity of the underlying simple graph, and the specific remaining eight-vertex path used below.

Replace each vertex by a separate K₅,₄, using its five vertices in the larger part as the five incident-edge ports. Make each multigraph edge an edge between its two assigned ports. This gives a simple graph H with 90 vertices; parallel skeleton edges connect distinct port vertices. Every vertex has degree five. A traversal covering one block must use exactly two external edges: each external incidence is in the larger part, and summing degree two on the two parts leaves a difference 2(5−4). A Hamilton cycle's restriction to that block is then one spanning path. Contracting each path would be a Hamilton cycle of the Petersen skeleton, impossible.

For 5-vertex-connectivity, delete fewer than five vertices. If every remaining block has both parts represented, its remainder is connected, and each removed vertex deletes at most one external skeleton edge. At least a connected spanning skeleton survives by the five-edge cut bound. Missing the whole larger part would require five deletions. The only remaining case is deletion of all four vertices in the smaller part of one block and nothing else: the other nine blocks are connected along the Petersen graph with that block's vertex removed, and each of the five remaining ports of the exceptional block still attaches to them. This proves vertex-connectivity at least five; degree five bounds it above. Connectivity of the Petersen graph after one deletion follows, for example, because both rings originally joined by all five spokes leave two connected ring fragments with surviving spokes, or one intact ring and one connected path.

## The exact five-port signature

In block v=0, delete the port vertex x attached to one of the two copies of edge 0–1. The cap H−x has four ports at the vertices of the smaller part of block 0, plus one external port y in block 1. Its modified block is K₄,₄. Every size-two state is impossible: a spanning path between its two chosen ports would extend through x to a Hamilton cycle of H.

Let a=1, b=4, t=5. The other four skeleton incidences at block 0 are a,b,b,t. The path
    (1,2,3,8,6,9,7,5)
covers precisely the vertices of the skeleton other than 0 and 4. In the ordinary blocks, every desired two-port spanning path is obtained by alternating the two parts of K₅,₄.

- **Four inside ports.** Use all four remaining skeleton incidences, and a perfect matching of the modified K₄,₄ from the four inside ports to them. The pair of b incidences forms a path through block b. The a and t incidences form the other path via the displayed skeleton path.
- **The outside port plus three inside ports.** Use the three skeleton incidences b,b,t. The outside port starts the path at block a, where the other local path end follows the displayed skeleton path to t. In the modified block join the three selected vertices on each side by three paths: two direct edges and one path of length three using the two otherwise unused vertices. The other path again runs through b.

The four inside ports are interchangeable by graph automorphisms of the cap. These constructions realize all three pairings of the inside set and all three pairings of each four-set containing the outside port. Thus all 15 states have a spanning two-path cover. No zero-port state can participate in a spanning cycle that reaches outside, and odd-sized sets cannot be the boundary of a collection of paths.

## A forced-four minimum cut

Take two copies of the cap and match their five corresponding ports. Both copies support all pairings of each four-set, so choose two distinct pairings of the same four-set. Combining their spanning path covers and the four matched edges gives one Hamilton cycle. In every Hamilton cycle of the joined graph the five-edge seam is crossed positively and evenly: a two-edge crossing would require the nonexistent two-port cap path, so the crossing count is exactly four.

The joining operation preserves 5-vertex-connectivity, more generally for deleting and matching degree-k vertices in k-connected simple graphs. Remove fewer than k vertices in the joined graph. If at most k−2 were removed on each side, each side remains connected after its original join vertex is deleted, and at least one matching edge survives. If all k−1 removals are on one side, every component on that side after deleting the original join vertex contains one of its surviving former neighbors, since reinserting that vertex restores connectivity. Each such neighbor joins the wholly intact other side. This proves the connectivity claim for the 178-vertex example.

## Verification and scope

- `python3 construct_cap.py` independently checks the weighted skeleton, constructs and checks all 15 spanning two-path covers, and produces and checks a concrete 178-vertex Hamilton cycle and its four seam crossings.
- `lake env lean PetersenQuinticCap.lean` checks degree, every skeleton cut, a literal Petersen non-Hamiltonian count, and the required spanning path. It does not formalize the whole 178-vertex construction or its connectivity proof.
- For a bounded-cycle infinite family the remaining problem is to find repeatable cells or filters whose accepting routes do not branch. The cap alone resolves neither that transfer condition nor the quintic question.
- Primary papers were rechecked for the underlying construction and open problem. Direct Google results were unavailable for the most recent check; no priority claim is made.
