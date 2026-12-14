# Equal open shores need not synchronize their odd terminal lengths

This is an all-length obstruction to a terminal-spectrum-only strategy, not a counterexample to Erdős–Gyárfás. Let each open shore be a triangle and a 9-cycle with one shared vertex j, and attach one terminal a on the triangle away from j, and one terminal b on the 9-cycle away from j. In shore A choose the two j–b arcs of lengths 2,7; in shore B choose lengths 3,6. Their a–j choices are lengths 1,2 in either case. Every simple a–b path crosses j exactly once, so the full (not truncated) terminal spectra are

    A: {3,4,8,9}
    B: {4,5,7,8}.

Both open shores have exactly 11 vertices and 12 edges. Add a new apex joined just to a,b to cap either shore. Each capped graph is biconnected: deleting j leaves its two former cycles joined by the cap, deleting the apex leaves the connected uncapped shore, and deleting any other vertex leaves each cycle as a connected path or intact cycle through j. The capped blocks are 2-degenerate. To see this, first remove the apex of degree two; all remaining vertices except j then have degree two, and every nonempty induced subgraph contains a degree-at-most-two vertex (or consists of j alone). The full simple cycle spectra of the capped graphs are respectively {3,5,6,9,10,11}, {3,6,7,9,10}, by taking the original two cycles or closing a terminal path via the apex. Neither contains any dyadic cycle. Indeed, every edge of each capped graph lies on a cycle of length dyadic-plus-one, as required by the published [Ducoffe–Dumitru Lemma 2.1](https://arxiv.org/html/2609.28594v1) for a minimum counterexample: the triangle and 9-cycle edges use those cycles directly, and the new apex edges use the 5-cycle on side A or the 9-cycle formed by the cap on side B.

All three existing gluing constraints hold for every same- or mixed-shore pairing. Here each entry is a choice (x,y), and x+y+t is dyadic in the indicated column:

    pairing      t=0      t=1      t=2
    A,A          4,4      3,4      3,3
    A,B          3,5      3,4      9,5
    B,B          4,4      7,8      7,7

Nevertheless the terminal spectra of lengths dyadic-minus-one are {3} for A and {7} for B, disjoint. In particular one cannot force equality of these completion lengths solely from equal shore size and edge count, exact unrestricted dyadic-absence in the capped blocks, 2-degeneracy, the dyadic-plus-one edge condition, and all three same/mixed terminal gluing offset constraints. The actual graph witnesses even retain the biconnected-block structure of [Theorem 2.3](https://arxiv.org/html/2609.28594v1). The missing hypothesis is degree: the cap blocks have degree-two internal vertices, and identifying their apices does not make a minimum-degree-three graph. There is no claim about the possibility of similarly sparse terminal spectra under that additional degree condition.
