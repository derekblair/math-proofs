# All four complementary cycles can be necessary for a Hamilton alternate

Take the red Hamilton cycle `0–1–…–14–0`. Add four vertex-disjoint blue cycles (close each list cyclically):

```
B0 = (11,0,13)
B1 = (6,3,1,4)
B2 = (12,7,14,9)
B3 = (2,8,5,10)
```

This is a simple 4-regular graph whose smallest nontrivial edge cut has size six. It has exactly 371 undirected Hamilton cycles. The planted red cycle is the only Hamilton cycle that uses no edge from at least one of the four blue components. Every one of the 370 alternatives uses an edge from **each** complementary component. The following is one alternate, with the closing edge to 0 understood:

```
0,1,2,3,4,6,7,8,5,10,11,12,9,14,13
```

## Two precise consequences

1. **Deleting an entire complementary component is not a complete route.** If the blue edges of any nonempty set of components are deleted, the vertices of those components retain only their two red edges. Suppress their maximal red paths to labelled cap edges in the smaller multigraph. A Hamilton cycle of the original graph avoiding the deleted blue edges is equivalent to a Hamilton cycle on the remaining vertices that keeps every cap representing a nonempty deleted interior. The equivalence follows by traversing or expanding the forced degree-two paths. In the displayed graph, leaving a proper subset of blue components gives only the planted cycle in the original graph, so no capped version of a smaller-case theorem can guarantee a second one by this route. The conclusion is about deleting whole blue components and keeping the original red paths, not about more general reductions. The empty remaining set is trivially just the red cycle.
2. **Support-only parity cannot rule out the uniqueness pattern.** For a subset S of the four blue labels, let H(S) count Hamilton cycles whose blue edges use only labels in S. Then H(S)=1 for every proper S and H(all)=371. Hence the full 16-entry vector modulo two is identically 1, the same pattern posited by uniqueness. In exact-support coordinates, the only nonzero counts are 1 at the empty set and 370 at the full set. Thus even using all Boolean combinations of the component-use flags modulo two does not remove this obstruction. Moduli dividing 370 have the same blind spot here. Edge-level or more informative parity identities are not ruled out.

## Verification

The reference vertex-path traversal starts at vertex 0, uses no vertex twice, and at the end accepts exactly those paths whose last vertex has an allowed edge back to 0 and whose first step is smaller than the last vertex. This counts each undirected Hamilton cycle exactly once. Iterate with no forbidden label and with each of the four blue labels individually forbidden. Checking one forbidden label at a time covers every proper support. The independent code checks every nontrivial shore. The Lean certificate checks a smaller exhaustive set: a cut of size at most four crosses the red cycle either twice or four times. In the first case the shore is a cyclic interval; in the second it must cross zero blue edges, so it is a union of entire blue components. Lean checks all 180 nontrivial cyclic intervals and all 14 proper nonempty unions of blue components, and checks the cut of {0,1} equals six. The reduction from general cuts is written here, not separately formalized. The graph's degree bound means “no nontrivial cut below six,” not 6-edge-connected.

The independent Node replay uses a different representation: binary inclusion or exclusion of edges, propagation of all vertex degree-two constraints, and connectivity of every complete selection. It ran 1,723 recursion states over the five counts, matches support counts 1 and 370, and checked all 32,736 oriented nontrivial shores. The fixture arose from searching for graphs with no proper-support alternative, not from an assumed parity result. The search is not a census or minimum-order claim.

```sh
lean SheehanAllFourSupport.lean
node sheehan-all-four-support.js
```

Background: [Thomason, Hamiltonian Cycles and Uniquely Edge Colourable Graphs](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) and [Thomassen, Independent Dominating Sets and a Second Hamiltonian Cycle in Regular Graphs](https://www.sciencedirect.com/science/article/pii/S0095895697917949). Their parity and sufficient-condition approaches are distinct from the support-only assumption tested here. This is not a counterexample to Sheehan’s conjecture: the graph has 370 other Hamilton cycles. No priority claim.
