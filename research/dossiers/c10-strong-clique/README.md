# C10-free strong cliques and the proposed exact profile

**Formal verification is partial.** The [paper](../../../preprints/c10-strong-clique/paper.pdf)
and [Lean proof map](../../../lean/docs/c10-strong-clique.md) give unconditional
exact values for caps 0 through 5 and every cap at least 10. All lower bounds
are proved in Lean. For caps 6 through 9 some upper bounds in this dossier
still rely on paper arguments and external computations. See
[VERIFY-183](../../../VERIFY-183.md) for the remaining obligations.

The dossier concerns the C10 case of
[Cames van Batenburg–Kang–Pirot Conjecture 7](https://arxiv.org/html/1903.06087#S1).
It proposes the value 9Δ − 36 for Δ ≥ 9. At cap 8 the original formula
is false by the [one-chord family](../even-cycle-strong-clique/OneChordCounterexample.lean).
The proposed maxima in finite simple graphs with no ordinary ten-cycle are

| Maximum degree at most Δ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | Δ≥9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Maximum strong-clique size | 0 | 1 | 5 | 10 | 18 | 22 | 28 | 34 | 39 | 9Δ−36 |

See [caps zero through six](LOW-DEGREES.md), [cap seven](DEGREE7.md),
and [cap eight](DEGREE8.md). An [alternative cap-six argument](LOW-DEGREES.md#an-alternative-proof-for-five-matched-pairs-at-cap-six)
uses only the matching decomposition, degree sums and short paths for
the remaining five-pair case. It has not been formalized. The computations and replay instructions
below describe the original research checks. The formal proof uses
separate certificates checked by the Lean kernel. No priority claim.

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
3. For k≤6, take a Tutte–Berge witness S in H. If the components of
   H−S have orders n_C and j_C = floor(n_C/2), then
   k = |S| + sum_C j_C. At most Δ|S| edges touch S. For Δ≥13,
   each component contributes at most binom(n_C,2) ≤ 13j_C ≤ Δj_C.
   The same bound with 12 in place of 13 applies at Δ=12 unless
   some component has order 13. In that case j_C=6, so S is empty
   and all other components are isolated vertices. If the component
   had at least 73 edges, at most five edges of the complete graph on
   13 vertices would be missing. A uniformly random unoriented
   10-cycle in that complete graph contains any fixed edge with
   probability 10/78, by symmetry. The probability of using any
   missing edge is at most 50/78<1, so the component would contain
   a 10-cycle. This is impossible since H is a subgraph of G. Thus
   |H| ≤ 6Δ ≤ 9Δ−36 for all Δ≥12. The Lean proof obtains a sufficient
   decomposition directly from Tutte’s theorem. An additional
   [degree-eleven paper argument](DEGREE11-SMALL-MATCHING.md) gives
   63 edges at Δ=11 using the same formula and the strong-adjacency
   condition on a six-vertex cover. At Δ=10 the
   [degree-ten reduction and exact check](DEGREE10-SMALL-MATCHING.md)
   prove the target of 54 for k≤6. The [Lean proof](../../../lean/MathProofs/C10StrongClique/Middle/TenCover.lean) handles the cover directly. At Δ=9 the [degree-nine proof](DEGREE9.md) closes all k≤6 cases.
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
   the same augmentation argument. At caps 10 through 16 the
   exact arithmetic closes every feasible chart except one seven-pair
   chart. Infeasible charts have an internal degree above the cap;
   a contact mask must also fit the exterior vertex's degree and
   leave one degree slot at each contacted support vertex. At cap 16
   all masks are below or at the degree constraints: the support has
   at most 16 vertices and any internal row degree is at most 15.
   The set of admitted masks stays fixed thereafter, so the bound
   grows by at most k per unit increase in cap. At cap nine the five nonhairy
   size-seven stock exceptions are handled by exact contact capacity replay;
   the size-eight comparison still succeeds across its full atlas.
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
the K9. The [Lean construction](C10HairyNineWitness.lean) checks
the degree bound, absence of an ordinary 10-cycle, strength, and
the lower bound for every Δ ≥ 9.

Run `bash replay.sh` with C++17 and Python 3. It regenerates both
scaffold banks, the ambient chart banks, and all stock computations.
