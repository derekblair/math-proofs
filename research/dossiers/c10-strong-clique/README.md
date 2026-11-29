# C10-free strong cliques: sharp bound for degree caps at least 19

For degree cap Δ ≥ 19, the largest strong clique in a finite simple
graph with no ordinary 10-cycle has size 9Δ − 36. This draft supplies a
paper reduction and an exact replay, **not an end-to-end Lean proof**.
It concerns the large-degree range of the C10 case of
[Cames van Batenburg–Kang–Pirot Conjecture 7](https://arxiv.org/html/1903.06087#S1).
It does not resolve caps 9–18 or the corresponding cases for longer
cycles. At cap 8 the original formula is false, by the separate
[Lean-verified one-chord family](https://github.com/derekblair/math-proofs/blob/d07694461fc06a40e417fdf09cc62a88ad5baa9c/research/dossiers/even-cycle-strong-clique/OneChordCounterexample.lean).
No priority claim.

Let G be the ambient graph and H the subgraph of selected edges. Every
pair of edges in H shares a vertex or has an ambient edge joining their
endpoints. Take a maximum matching of k edges in H.

1. Between any two matched edges, select one ambient bridge. Extend
   these paired scaffolds one pair at a time, testing four choices for
   each old-pair bridge, and discard exactly the branches that produce
   a 10-cycle. Quotient only by isomorphisms preserving the designated
   pairs. Two independent implementations agree on the sequence
   1, 1, 4, 19, 238, 236, 41, 4, 1, 0 for k=1,…,10. The only
   nine-pair scaffold is the complete graph K9 with one spoke to a
   private leaf at each vertex. The absence of a matching of size ten
   also follows from [Cho, Choi, Kim and Park, Lemma 4.3](https://arxiv.org/html/2003.10139#S4).
2. For k=9, a noncore vertex cannot meet two of the designated core/leaf
   pairs. If it sees two cores, use a length-eight core path. If it sees
   a core and a leaf of distinct pairs, use a length-seven core path
   and that leaf's spoke. If it sees two leaves, use a length-six core
   path and two spokes. In each case the two edges from the noncore
   vertex close a 10-cycle. A selected leaf meets its own pair via its
   spoke. Thus an edge with both endpoints outside the core cannot be
   strong to all nine matching edges. All selected edges meet the core,
   so the sum of ambient core degrees less the 36 internal clique edges
   gives the bound.
3. For k≤6, the elementary bound is kΔ + binom(k,2) + k ≤ 6Δ + 21,
   which suffices at Δ≥19. Indeed, unmatched vertices are independent
   in H, and the two ends of a matched edge cannot have distinct
   selected outside neighbors. Select one endpoint per pair to cover
   all but at most one exterior edge per pair. At most binom(k,2)
   internal edges avoid this set of k selected vertices.
4. For k=7 or 8, add optional edges on the support in sorted order,
   pruning presence if the edge closes a nine-edge path. This gives
   2,793 and 22 ambient charts, respectively. An exterior vertex's
   ambient contact mask cannot include both ends of an eight-edge
   support path. Within such a mask, a selected port must meet every
   matched pair by adjacency or equality through the port or the
   outside vertex. The internal bound counts only ambient support
   edges that can meet all the pairs. For each matching pair, use
   the larger of the two active degree rooms, or two if an admitted
   contact mask can use both ports. This is a valid stock bound by
   the same augmentation argument. At cap 19 the arithmetic closes
   all charts except for one seven-pair chart. All masks admit their
   degree constraints by this cap: the largest support has 16 vertices
   and any induced row degree is at most 15. With the masks stable
   thereafter, the bound grows by at most k per unit increase in cap,
   so every successful comparison propagates.
5. The exceptional chart consists exactly of the hairy K7 support,
   including the seven matched leaves. An exterior vertex cannot
   see two of these leaves: the Hamilton path in the K7 between their
   core neighbors, the two spokes, and the two exterior contacts
   make a 10-cycle. If an exterior vertex has a selected edge to
   a leaf, it must see all six other cores to meet every pair. Two
   such exterior vertices x,y cannot coexist. Let ℓᵢ be a leaf
   attached to x and cᵢ its core. Choose a distinct core a adjacent
   to x and distinct cores b,c adjacent to y, all different from cᵢ.
   Using the three remaining cores between a and b gives the 10-cycle
   ℓᵢ,x,a,three remaining cores,b,y,c,cᵢ,ℓᵢ. The exact replay checks
   these 196 ordered mask-pair witnesses. Thus at most one selected
   edge avoids the seven cores: within the support there are no
   leaf–leaf edges, and maximality forbids edges between unmatched
   vertices. The resulting bound is 7Δ−21+1 ≤ 9Δ−36.

Equality is attained by K9 with Δ−8 private leaves at each vertex.
Every edge is strong to every other and every cycle stays within
the K9.

Run `bash replay.sh` with C++17 and Python 3. It regenerates both
scaffold banks, the ambient chart banks, and all stock computations.
