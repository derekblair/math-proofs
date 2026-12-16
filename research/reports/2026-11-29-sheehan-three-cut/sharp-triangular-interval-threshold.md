# Sharp five-triangle threshold for the matching-interval method

**Statement.** Suppose a fixed red Hamilton cycle in a simple quartic graph has complement consisting of k green triangles. If k≤4, some nonempty red interval induces a green perfect matching. For every k≥5, there is a 4-edge-connected such graph with **no** matched red interval but at least 2^floor(k/5) Hamilton cycles. This is a sharp failure threshold for the interval method in the all-triangle case, not a counterexample to Sheehan.

The broader existence question in this all-triangle class already follows from [Fleischner–Stiebitz, Theorem 1.1](https://doi.org/10.1016/0012-365X(92)90588-7): any color class of their proper three-coloring is independent on the red cycle and meets every green triangle, so Thomassen’s red-independent, green-dominating criterion applies. The contribution here is about a different proof method and explicit plentiful alternatives, not the existence claim itself.

Label the green triangles by k colors, giving the red cycle a cyclic word of length 3k with every color occurring three times. A red interval has a perfect green matching exactly when every color appears an even number of times in it: its induced triangle subgraphs can then contain only zero or two vertices. Keep the prefix-parity vector at each cut of the red cycle, identifying a vector with its simultaneous complement. There are only 2^(k−1) classes. A collision between distinct cuts implies a matched red interval: if the actual parity vectors agree, take the forward subword; if they are complementary, the reverse cyclic subword has parity zero, since the full word has odd parity in every color. For k≤4, 3k>2^(k−1), so there must be a collision. FoldedParityCollision.lean checks the general finite pigeonhole statement and the order-four inequality in Lean.

For k=5,6,7,8,9 use the five explicit words and alternate terminal paths in the companion sources. In each base word:
1. Every color occurs three times and cyclic red neighbors have different colors.
2. All 3k cut vectors are distinct modulo simultaneous complement.
3. The interlacement graph of colors is connected (two colors are joined when they occur cyclically as A,B,A,B).
4. The alternate spanning terminal path uses the first and last red edges and only uses monochromatic chords whose endpoints are interior.

These conditions are checked in Lean by kernel reduction using only concrete finite data. For example, the first obstruction has the red word
    0,1,0,2,1,3,1,2,4,3,2,0,4,3,4
and the alternate path on positions
    0,1,2,3,10,11,12,8,7,6,4,5,9,13,14.

For arbitrary k≥5, write k=5q+r, 0≤r<5, and concatenate q−1 five-color blocks and one (5+r)-color block, all on disjoint palettes. Swap the two adjacent end colors at each linear block boundary, not at the cyclic wrap. The proof of [the four-palette construction](sheehan-matched-intervals.md) applies with variable palette sizes: ordinary cut states have at most one partial palette, new boundary states have two, and each modified state has its own pair of partial palettes. These signatures are invariant under complement. Within one partial palette, the other palettes prevent a complement collision when there is another block, and within a single block the explicit certificate already excludes it. Thus there are no cut collisions and no matched intervals. Each swap creates an interlacement between its two palettes without destroying within-palette interlacement, so the full interlacement graph is connected. This rules out a green-closed proper red interval, hence a two-edge cut; all quartic cuts are even and the red cycle crosses every nontrivial cut. The graph has edge connectivity four. Interior chord choices are unchanged by swapping terminal colors, so independently selecting each block's alternate path yields 2^q distinct Hamilton cycles.

The separate exact replay checks each base gadget, the composition through k=30 and all 374 listed block-choice cycles in those instances. The parity/graph lifting is written; Lean checks the five exact base gadgets, not the unbounded theorem.
