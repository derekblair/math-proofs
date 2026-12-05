# Exact clique and antichain histograms from bounded-width contractions

**Written result.** Given a graph with a contraction sequence of red
degree at most d and a bound K, count its cliques of every size
up to K in f(d,K) n^O(1) deterministic bit time. On a poset of
ordinary width w, this counts its antichains of every size and
hence all its order ideals in f(w) n^O(1) bit time, without a
contraction witness supplied. It does **not** count global paths
through the ideal lattice, so it does not solve the open question
of counting linear extensions by the width of the poset.

The dynamic-programming structure is directly related to
[Twin-width III](https://arxiv.org/abs/2007.14161), which uses small
connected red supports for optimization and decision. The
[local-type enumeration proof in Twin-width and Types, §5](https://arxiv.org/abs/2206.08248)
also naturally suggests exact counting, since its fundamental
operations are disjoint union and Cartesian product. The report
gives the explicit direct count recurrence and implementation,
rather than asserting novelty for that broad observation.
[Dyer et al., Theorem 14](https://arxiv.org/abs/1808.09853)
prove counting k-cliques is #W[1]-complete on unbounded-width
cocomparability graphs. That parameter is k alone, not the width
of the input poset, which can be large in their bipartite reduction.
The narrower positive result here is not in conflict.

## States and transition

Let each contracted part be the set of original vertices it
represents. On different parts a black pair means all cross
pairs are edges, a white pair means none are edges, and red means
the pair lacks homogeneous adjacency. A state is a nonempty
set S of occupied parts and strictly positive integers a_x for
x in S with ∑ a_x≤K. Its true value is the number of cliques C
of original vertices with exactly a_x vertices from each x∈S,
and no vertex outside those parts. Store only states in which
S is connected in the current graph of red pairs.

An arbitrary support can still be evaluated: split it into
its connected components under red edges **induced by the
support**. Across different components every pair of parts
is homogeneous. If even one such pair is white, the value
is zero. Otherwise all these pairs are black and the choices
inside the separate components multiply. Because occupied
parts are disjoint, union is a bijection from their product
onto cliques with that precise occupancy.

Start with singleton parts (only their occupancy-one connected
states are nonzero). When x,y merge into z, a connected state
not containing z is unchanged: among its parts no color or
membership changed. For a connected state containing z,
split its multiplicity a_z into each pair i,a_z−i with
0≤i≤a_z, omitting unoccupied x or y. Each split is a different
occupancy vector before the merge and contributes disjointly.
Evaluate it by the preceding red-component rule before
committing the merge, and sum the answers. This accounts for
both multiplicities and cross-part adjacency without guessing
a decomposition of the actual clique. When a single part
remains, its state at multiplicity h counts the h-cliques
of the original graph.

At each merge the connected states containing z have supports
of size at most K. Red maximum degree d bounds their number
by a function of d,K: for example enumerate connected sets
by growing each from z using adjacent red vertices and
deduplicate. Multiplicity splits are also parameter-bounded.
Use fresh part identifiers to retain earlier states needed
for unchanged supports and read only premerge counts while
building the new states. Computing or updating the pair colors
can use at most O(n²) explicit work across all merges.
Counts are at most n^K and use O(K log(n+1)) bits.
This establishes the written deterministic bound. Complementing
the graph gives the identical independent-set algorithm.

## Application to posets and exact sampling

For a finite poset an antichain is a clique of its
incomparability graph. [Balabán–Hliněný, IPEC 2021](https://doi.org/10.4230/LIPIcs.IPEC.2021.6)
construct a directed poset contraction sequence of red degree
O(w) in polynomial time. On projecting a directed relation
to the undirected incomparable-pair graph, any uniformly
directed or uniformly incomparable pair is still homogeneous.
The projected sequence therefore has red degree no larger.
Use K=w, computable by the ordinary chain-decomposition
algorithm. Every order ideal is the downward closure of its
unique antichain of maximal elements, and every antichain
arises this way, giving the ideal count from the histogram.
This bypasses visiting every ideal individually.

One may rank, unrank, or sample uniformly among antichains of
any specified size. For example, condition on the least label
in a fixed label ordering, restrict to the higher-labelled
neighbors of the chosen vertex in the incomparability graph,
and use the exact smaller clique counts recursively. Restricting
a contraction sequence to an induced subgraph only removes
empty parts and can convert some red relations into homogeneous
ones, so its width does not increase. An exact uniform integer
rank gives exact uniform sampling; total ideals can be handled
by the same order after first selecting a size class. This does
not give the count, ranking, or sampling of the poset's
linear extensions.

## Verification

[The prototype](twin-width-cliques.py) implements the direct
count recurrence when a graph and its contraction sequence are
supplied; the poset-specific contraction constructor is a cited
algorithm, not implemented in this prototype. Random contractions
were checked on 224 labelled graph histograms against literal
subset enumeration, and 108 labelled posets were checked
against independent ideal enumeration. Lean's
[TwinWidthCounting.lean](TwinWidthCounting.lean) checks both
the valid black-cross union and impossible white-cross cases.
The full algorithms and bit bound are not end-to-end formalized.
