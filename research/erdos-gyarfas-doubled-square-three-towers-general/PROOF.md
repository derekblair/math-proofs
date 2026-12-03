# Three cyclic three-covers of every dyadic doubled square

**Theorem.** Fix a power of two `m ≥ 4` and an integer `0 < ℓ < 2m`. Take two disjoint cycles of length `2m`, mark antipodal vertices on each, and join corresponding marked vertices by two internally disjoint paths, otherwise disjoint from the cycles, with lengths `ℓ` and `2m − ℓ`. Every graph obtained by three successive cyclic three-covers of this graph contains a simple cycle whose length is a power of two. Any lift may disconnect.

Suppress degree-two vertices to retain a weighted multigraph on the four marked vertices. A path of length `k` becomes one edge of weight `k`; a cyclic cover of the original paths has the same compact description, with the sum of oriented gains along each path as its edge gain. Every simple compact circuit expands to a simple cycle, including a two-edge circuit using distinct parallel arcs. Normalize on a spanning tree, leaving three gains. Inverting the deck group identifies the two nonzero scalar multiples.

If the first gain vector is zero, restrict both remaining covers to the preimage of one copy, and apply the [scale-invariant two-cover theorem](../erdos-gyarfas-petersen-degree27-doubled-square/PROOF.md). The normalized pure connector gain `(0,0,1)` was already covered by the [six-bubble ring argument and exact replay](../erdos-gyarfas-doubled-square-pure-connector-three-lifts/PROOF.md). Neither of these two cases is part of the new atlas.

## The twelve remaining first gains

For each of the twelve normalized first gains the atlas gives a compact subgraph embedded by literal internally disjoint paths of the first lift. Eleven cores have cycle-space rank four and the `(1,2,0)` core has rank five. Each of the final two covers restricts to a cyclic cover of this embedded subgraph. At either step a zero normalized gain yields disjoint identical copies, of which only one need be considered.

The checker verifies the embeddings and then enumerates all normalized gain vectors for the second step on each core. For each, it enumerates simple dyadic circuits in that lift and keeps only circuits with zero connector imbalance. A circuit lifts unchanged into the final graph if its signed chord-incidence form annihilates the last gain vector. The verifier unions these hyperplanes exactly with ternary-indexed bitsets. For every residual nonzero last gain, up to sign, it checks a literal simple compact circuit in the final graph. There are 41,917 residual circuits with reference lengths 32, 64, 128, or 256; there are no residual zero gains. In particular the row `(1,1,1)` uses an alternate balanced length-256 circuit for the one residual case whose earlier certificate was not balanced.

## Why one atlas works for every split

A circuit length is `am + bℓ + c(2m − ℓ)`, where `a, b, c` are traversal counts. On the same sequence of compact edges, equality of length at `(m, ℓ) = (4, 1)` and `(4, 2)` forces `b = c`. The checker uses these two evaluations for every accepted circuit and checks both compact path embeddings with their corresponding weights. Thus the reference length is exactly `4(a + 2b)`, and the length at general parameters is `m(a + 2b)`, a power of two whenever `m` is. Simplicity, voltages, and connectivity of the core depend on the edge incidences only, not the positive path lengths.

Run `python verify.py` for the independent exact replay. The earlier pure connector and two-cover replays are separate. This is an infinite-parameter local theorem with a finite computational certificate, not an end-to-end proof in Lean, not a four-cover claim, and not a resolution of the full Erdős–Gyárfás conjecture.
