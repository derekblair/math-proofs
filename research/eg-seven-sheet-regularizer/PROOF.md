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
