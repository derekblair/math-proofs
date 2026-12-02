# Two matched rails: unbounded bipartite class and exact census through 14

This is a restricted local path-cover statement, not unrestricted Sheehan. A timber graph on disjoint red m-vertex paths A and B has a perfect matching p between them. The reference terminal cover is the two red rails themselves. The question is whether another spanning two-path cover exists with exactly the same set of four endpoints; its pairing of those four need not be the reference pairing (indeed m=2 disproves that stronger assertion).

## Unbounded structural subclasses

If m is even and p either preserves or reverses index parity everywhere, the graph is bipartite: choose each rail's alternating vertex colors with the phase making every rung cross color. Each rail has opposite-colored endpoints. Pair the two terminal colors monochromatically across the two rails; add one fresh degree-two vertex for each chosen pair, making a length-two path. Both new paths are forced in any Hamilton cycle of this simple bipartite completion. All original terminals now have degree three, and all original interiors already have degree three. The reference red rails do give a Hamilton cycle after closure. By [Bondy–Jackson, Vertices of Small Degree in Uniquely Hamiltonian Graphs](https://www.sciencedirect.com/science/article/pii/S0095895698918457) a uniquely Hamiltonian bipartite graph has at least four degree-two vertices. Here exactly two exist, so a second cycle exists and removing both closure paths gives a second terminal cover. For even m this proves the entire bipartite subclass. More generally, the same closure proof works for any bipartite graph of minimum degree three except four degree-two terminals and a reference spanning two-path cover whose paths have opposite-colored endpoints each.

For any m≥3, if p matches a terminal of A to a terminal of B, delete these two vertices. An alternate cover of the shorter equal rails lifts by restoring the removed two tail edges, preserving components and terminal set. Thus the preceding theorem also covers odd bipartite instances having a terminal rung, since deletion preserves global parity type up to reversing a rail's parity convention.

A proper common interval, i.e. consecutive A labels with consecutive B images, of length k with 2≤k<m, induces a smaller two-rail problem. Any alternate there lifts by separately attaching the unchanged tails at each of its four terminal endpoints. The tails may be empty, but are always disjoint and have no other selected edges. Hence a minimal counterexample must be a simple permutation (no proper nontrivial common interval).

## Exact fast exhaustive extension

`sheehan-prefix-simple.cpp` uses DFS assigning p(0),p(1),... . For each new assigned label, if it completes a nonempty active A subset S with an even-run mask and its fully assigned image p(S) has even runs, check the unique proposed switch by union-find. All red edges other than the forced matching of each run are kept, and only S's green rungs are selected. Consecutive rails ensure an even run has precisely one deleted matching. The graph automatically has exactly four degree-one vertices and all others degree two; it is a terminal cover iff the union is acyclic. The check depends on no unassigned p values, so a successful prefix removes its entire subtree. Adjacent positions with adjacent images yield an immediate 2-switch. Completed proper common intervals can also be pruned by the proven lifting reduction and induction with prior m≤11. B reversal normalizes p(0)<p(m−1). Before the last label, reject if all unused values are below p(0). The DFS otherwise enumerates all remaining prefixes, and reports a failure on any surviving length-m prefix.

Run:
```sh
g++ -O3 -std=c++17 sheehan-prefix-simple.cpp -o sheehan-prefix-simple
sheehan-prefix-simple 12
sheehan-prefix-simple 13
sheehan-prefix-simple 14
```
Verified no full surviving permutation: counts of visited prefixes at depth m−1 were 6,684, 17,702, 46,874 respectively; depths m had zero survivors. Recorded wall times 1.655 s, 17.189 s and 2m49.322 s. Thus the earlier arbitrary matching m≤11 conclusion extends through m≤14. This exact census is not a Lean kernel proof.

## Limits of the obvious universal methods

The choice to delete only from each rail's fixed full perfect matching (pairs 0−1,2−3,...) is not sufficient, even on simple permutations. The simple m=8 instance p=(1,3,5,0,7,4,6,2) has a single alternating component in the union of the two normalized deleted matchings after contracting rungs, so any nonempty normalized candidate switches all eight. That candidate has a cycle. A real alternate exists with switched indices {0,1,2,3,5,6}, deleting A edges at starts [0,2,5], B edges at starts [0,3,5], showing the needed shifted deletes. Replay `sheehan-default-simple.py`.

A four-port cap whose degree parities permit Thomason gluing and which has no spanning path between ports can never supply an odd compatible exterior multiplicity: add the two fixed cap exterior matching edges to make all degrees odd; every Hamilton cycle through one must traverse both or it would give a cap spanning path with that edge’s endpoints. Thomason implies even compatible count (when added edges are missing in the simple graph, or in a verified parity extension to edge-labeled multigraphs). Thus the direct trick of using a pure-four odd compatible exterior cap to force a local second cover by single-edge parity cannot work.

Contracting rungs produces two colored Hamilton paths on the same core vertex set. The [Fleischner–Molina–Smith–West two-path theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i1n4) gives a third such Hamilton path (or, via theorem proof, another decomposition in its endpoint arrangement under additional assumptions), but this is not a terminal cover upstairs: at each contracted vertex where both new paths mix colors, both would need to traverse the same single rung, so the natural simultaneous lift is invalid. No arbitrary-m general proof or exact counterexample found.

Klee's 1972 "Which generalized prisms admit H-circuits?" already studied the exact matched-rail object using four terminal Hamiltonian W-pairs (primary recent use: https://arxiv.org/html/2411.12606v3 §4 Prop 6). His "good" condition demands a spanning terminal path or a two-cover with cross pairing, not simply any alternate: the stated "bad" examples do not falsify this problem. Same reference pairing is false at m=2.

The odd parity-preserving simple case cannot be proved by taking all but one rung. Any single hole must be at an even index because the active runs must have even lengths. For m=17 and p=(14,7,16,9,4,13,2,5,12,1,6,11,0,15,8,3,10), all nine single holes leave a cycle. An actual alternate activates {0,1,13,14}, deletes red edges with starts [0,13] on A and [7,14] on B, and retains the original pairing. Independent exact graph traversal: `python sheehan-odd-one-hole-witness.py`. Thus this is a method obstruction, not a counterexample to alternate covers.
