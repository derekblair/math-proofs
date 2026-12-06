# A fixed coherent orientation can defeat every single-blue-arc flip

This is a finite obstruction to one possible route toward Sheehan, not a counterexample to Sheehan itself.

Take red cycle (0,1,2,3,4,5,6,7,8,9) and blue cycles (2,6,9,1,3,5,8), (4,7,0), all oriented as written. Their underlying union is simple, quartic and 4-vertex-connected. The red cycle is the unique directed Hamilton cycle in this orientation.

For each directed blue edge x→y, form the simple directed cycle Q from x→y followed by the red interval y→x. Reverse all arcs of Q, preserving indegree/outdegree two. In each of the ten resulting orientations the directed Hamilton-cycle count is zero. Thus the fixed-orientation single-blue flip approach is insufficient, even for a 4-connected quartic graph. The graph itself has 72 undirected Hamilton cycles; for example (0,9,1,3,5,8,2,6,7,4).

With the red orientation fixed and the two blue orientations independently reversed, the directed Hamilton-cycle counts are 1,4,1,1 when directions are ordered by their two-bit reversal masks. The four numbers of successful flips are 0,8,8,0. Consequently this example does **not** defeat freely selecting the coherent orientation, nor all possible directed-cycle reversals.

## Verification

SingleBlueFlip.lean uses kernel evaluation through `by decide` to check the directed counts, a literal undirected alternate, and all 176 deletion sets of at most three vertices. The independent JavaScript replay counts 144 rooted oriented undirected Hamilton walks, 72 undirected Hamilton cycles, and checks the four choices of orientation and all 40 flips. The finite certificate is not an end-to-end Lean formalization of the general graph-theoretic implication. No priority claim.
