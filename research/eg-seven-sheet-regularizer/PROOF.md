# A cubic completion of the 238-vertex cyclic seven-cover

This is a reproducible search checkpoint, **not** an improvement to the known avoidance bounds and **not** a counterexample to Erdős–Gyárfás. Begin with the minimum cyclic seven-sheet weighted tetrahedron from [FIRST-FAILING-DEGREE.md](../erdos-gyarfas-weighted-k4-five-dyadic/FIRST-FAILING-DEGREE.md), weights (1,1,2,2,1,29) and normalized chord voltages (1,1,3). In the 238-vertex edge-subdivision graph, 28 vertices have degree three and 210 have degree two. Pair the 30 subdivision positions in the base using 15 matching orbits with a cyclic shift on each. Lifting those orbit choices makes a spanning matching of the degree-two vertices. The result is a simple connected cubic graph.

The checker reconstructs the graph from the fixed orbit list in verify.cc and exhausts all simple cycles of lengths 4, 8 and 16, finding none. It then gives a **32-cycle**:
~~~
0 7 35 15 1 8 36 16 2 9 37 17 3 10 38 18
4 11 39 19 5 12 40 20 6 13 21 28 235 228 41 14
~~~
The only two matching orbits used by this displayed obstruction are the pair (4,33,4) and (32,5,2), placed at lifted edges 28--235 and 228--41 respectively. Thus these two matching choices together can safely be excluded if the same completion model is searched for 32-cycle avoidance. This eliminates that witness, not every 32-cycle.

The independent check enumerates lifted vertices, not closed walks in the quotient. Reordering the search or changing the discovery seed cannot affect the stated result. The search programs are provided separately: greedy.cc tries partial matchings with forbidden paths and treats a timed-out local decision as rejection; anneal.cc makes complete matching swaps and counts cycle orbits through size 16. In its incremental objective every cycle orbit containing any updated matching orbit is charged to the first such orbit; when its cycle uses \(r\) copies of that orbit, its \(r\) possible roots each contribute \(420/r\). A dyadic cycle cannot be fixed by a nontrivial order-seven deck translation, since such an action on its vertices would require its length to be divisible by seven. Thus these charges count the same orbit exactly once. The literal checker does not rely on the discovery counter.

~~~sh
g++ -O3 -std=c++17 verify.cc -o verify && ./verify
g++ -O3 -std=c++17 anneal.cc -o anneal && ./anneal 23 25000
~~~

No Lean check. No result about existence or nonexistence of a completion avoiding 32 or larger powers.

## An exact local impossibility for the fixed pairing

Changing only the 15 cyclic shifts of the displayed completion, while keeping its 15 unordered pairs of subdivision positions fixed, cannot avoid all four lengths 4, 8, 16, and 32. The certificate fixed_witnesses.jsonl contains just **25 concrete lifted cycles**. For each witness, the verifier reconstructs only its named matching orbits and the immutable graph, checks the actual cycle length and distinct vertices, and extracts the exact conjunction of shifts that makes that witness appear. Avoiding it means not choosing all those shifts simultaneously. Unit propagation on the 25 resulting forbidden conjunctions gives a contradiction at the root, without making any shift decision. No numerical solver is trusted for the final infeasibility check. It is only an obstruction for this particular pairing.

The discovery program mitm.cc enumerates even-length cycles by joining two internally vertex-disjoint simple half-paths with the same root and endpoint. Deck translations let it examine only one root sheet for a minimum-base vertex. It tags each witness by the matching orbits on it. lazy.py feeds only checked witness supports back as matching constraints. The restricted run first generated 1,720 valid cuts; the independent proof checker extracted 25 sufficient ones. The unrestricted heuristic did not find a completion in 80 rounds, which is not a certificate of nonexistence.

~~~sh
python fixed_verify.py
g++ -O3 -std=c++17 mitm.cc -o mitm
# Optional discovery replay (SciPy):
python lazy.py --fixed --witnesses raw-witnesses.jsonl
~~~

## Unrestricted single-orbit pruning

The same exact witness method independently rejects 1,840 of the 3,018 individually legal shifted pairing orbits: 26 by a 4-cycle, 30 by an 8-cycle, 90 by a 16-cycle, and 1,694 by a 32-cycle (one emitted witness per excluded orbit). All lifted paths for an orbit are searched with one representative of that orbit's new edge, and every emitted witness is then checked directly by the warm-start loader. This unary filter still permits a perfect matching of unshifted base pairs; it does not prove an unrestricted obstruction. The remaining multi-orbit exclusions can be added lazily.

~~~sh
g++ -O3 -std=c++17 unary.cc -o unary
./unary 32 > unary_witnesses.jsonl
python lazy.py --warm unary_witnesses.jsonl --rounds 60 --limit 200
~~~
