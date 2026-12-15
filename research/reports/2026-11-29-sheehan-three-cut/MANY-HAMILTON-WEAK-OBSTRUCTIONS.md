# Exponentially many Hamilton cycles defeat the weak-domination criterion

December 7, 2026. This strengthens ALL-SQUARE-SKELETON-OBSTRUCTION.md: in the same simple 4-connected quartic graph, not merely the planted Hamilton cycle but exponentially many different Hamilton cycles can fail Thomassen's weak-domination premise. This remains a proof-method obstruction, not a counterexample to Sheehan.

## 1. A port-packing obstruction lemma

Take four-port blocks joined by red matching seams along a simple 4-regular skeleton graph. Blue edges are internal to each block. Call a block ordinary if every nonempty state satisfying internal red independence and weak blue domination selects at least three of its four ports. Call a block modified if every such nonempty local state selects at least one port. An internal weak state means that for every internal red edge xy, selection of x forces y unselected with a selected blue neighbor, and vice versa. This is the exact restriction of Thomassen's global weak criterion (every red neighbor of the set must have a blue neighbor in it).

Assume the modified blocks are at pairwise skeleton distance at least three. Then no global nonempty weak state exists.

Proof: let k ordinary blocks be nonempty. They select at least 3k seam ports. Each ordinary block has at most one modified neighbor, because the skeleton is simple and two modified vertices cannot share a neighbor. Thus at most k selected ordinary seam ports can meet modified blocks. At least 2k must meet ordinary blocks. Each matched target port must be unselected (red independence) and blue-dominated by a selection in its own block, since blue edges remain internal. It therefore lies in a nonempty ordinary block. But there are at most k unselected ports among all those nonempty ordinary blocks. The matching provides distinct target ports; 2k≤k forces k=0. If a modified block were nonempty it would select some port, whose seam neighbor is ordinary because modified vertices are pairwise nonadjacent. That ordinary block is empty and cannot blue-dominate the neighbor. Contradiction. QED.

This argument does not require a fragile parity or transfer matrix, and allows arbitrary wiring of the individual ports consistent with the simple skeleton adjacency and arbitrary local modified path covers satisfying the stated port property.

## 2. Seven distinct replacement path covers of the eight-vertex block

Use the eight-vertex block from ALL-SQUARE-SKELETON-OBSTRUCTION.md:

    red paths (0,1), (2,3,4,5,6,7)
    blue squares (0,3,1,5), (2,6,4,7)
    ports 0,1,2,7.

The local graph is fixed. Each row below gives two vertex-disjoint spanning red paths, preserving the same endpoint pairs; blue edges are now exactly the local edges not used by the paths.

| First path | Second path |
|---|---|
| 0,1 | 2,3,4,5,6,7 |
| 0,3,4,5,1 | 2,6,7 |
| 0,3,4,6,5,1 | 2,7 |
| 0,3,1 | 2,6,5,4,7 |
| 0,5,4,3,1 | 2,6,7 |
| 0,5,6,4,3,1 | 2,7 |
| 0,5,1 | 2,3,4,6,7 |

All seven covers are distinct by their red edge sets. Each has complementary local degree two at every vertex: the seam still supplies the missing red port edge. Literal local-state enumeration has counts 3,11,9,6,11,9,8 respectively, including the empty state. The first cover has three selected ports in both nonempty states; in every other cover all nonempty states select at least one. These are finite checks of 256 masks per cover, kernel verified. There is no claim here that the list exhausts all possible covers beyond the displayed endpoints.

For an arbitrary simple 4-edge-connected quartic skeleton on m vertices, construct the original Hamiltonian lift as before, using a fixed Euler circuit to match ports. The resulting graph is unchanged and 4-vertex-connected. Greedily choose a distance-three packing P of skeleton vertices: after selecting a vertex remove all remaining candidates within distance two. Each removal discards at most 1+4+4*3=17 vertices, hence |P|≥ceil(m/17). In every non-packing block keep the original two red paths. Independently in each packing block select any of the seven displayed path covers. The unchanged Euler itinerary makes the concatenation a single Hamilton cycle for every assignment of variants, and all 7^|P| edge sets are distinct. Regard the entire packing as modified even if a block uses the first cover, which also satisfies the weaker modified property. The port-packing lemma shows that every one of these Hamilton cycles has NO nonempty red-independent weakly blue-dominating set relative to its own complement.

Thus for any simple 4-edge-connected quartic skeleton the same graph has at least 7^ceil(m/17) distinct Hamilton cycles whose complements defeat the criterion. This is stronger than the prior planted-cycle-only statement. We make no claim about all Hamilton cycles of the graph.

## 3. Explicit optimal-density packing family

Take the skeleton to be the square of a cyclic m-vertex graph, m=5k≥5. Its edges join cyclic distances one or two, so it is simple quartic. It is 4-edge-connected: the distance-one cycle crosses every proper nonempty cut at least twice; the distance-two factor either crosses at least twice or the cut is a union of whole distance-two components. For odd m that factor is one cycle, so the latter case is impossible; for even m the only proper nonempty union is a parity class, where every one of the m distance-one edges crosses. This gives cut size at least four.

Select the k vertices of indices 0,5,10,…,5(k−1). They have pairwise skeleton distance at least three because two skeleton steps span cyclic distance at most four (the singleton m=5 case is automatic). The packing density 1/5 is optimal for a distance-three packing in a simple 4-regular graph, since the closed neighborhoods of its members are disjoint and each has five vertices.

The lifted graph has N=8m=40k vertices and exactly the same 4-connectivity proof as before. It has at least

    7^k = 7^(N/40)

distinct Hamilton cycles all failing the weak domination criterion. The planted cycle's complement consists entirely of squares. Complements of modified Hamilton cycles may contain triangles, pentagons or octagons instead, so the all-square restriction is NOT asserted for every failing Hamilton. This specifically defeats a strategy of merely switching to any of this exponential family of alternate Hamilton cycles and reusing the same sufficient condition.

## Verification

ManyWeakObstructions.lean kernel-checks all seven vertex-roster/endpoint/edge and complementary degree constraints, distinct red edge sets, all 7*256 literal weak-state masks and the generic port-count arithmetic. Standard axioms only, no sorry or native_decide. The unbounded Euler, packing and graph-theoretic assembly proof is written, not end-to-end Lean.

many-weak-obstructions-replay.cjs independently constructs 22 simple skeleton lifts, including the four explicit squared-cycle examples m=5,10,15,20. It verifies 4,141 actual Hamilton variants with distinct edge sets and independently searches all compatible block states using assigned-neighbor constraints, 103,376 recursive state branches, no nonempty global witness. The four explicit squared-cycle instances enumerate all 2,800 variants. It uses separate literal local bitmask enumeration, not the port-count contradiction, to check seam consistency. The old local deletion connectivity proof applies unchanged to the fixed underlying graph. Independent authenticated interactive Gemini 4 Neon XHigh completed an exact review of the abstract port-packing lemma after the seam convention was clarified. It independently derived the injection 2|O|≤X≤|O| and the necessity of a nonempty ordinary block, matching the written proof; no unpublished files or literal block data were supplied. No alternate model.

Background Thomassen weak criterion, Jooken–Zamfirescu Lemma 14 https://arxiv.org/html/2606.02279v1. No priority claim, no full-conjecture resolution.
