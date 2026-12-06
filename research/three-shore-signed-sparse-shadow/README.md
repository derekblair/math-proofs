# Three-column exact motif counting by a sparse residual pair graph

**Theorem (arithmetic operations).** Fix k and a bipartite motif H whose
specified right shore has at most three vertices; its other shore may be
any fixed size. Supply a compressed bipartite host as a class on each left
vertex, a k-bit base signature on each right vertex, and a list of edits
per left vertex. A cross-edge is its base bit XOR its edit bit. Write n
for total vertices, s for all listed edit incidences, d for maximum edit
row degree, and p for the number of distinct unordered pairs of right
vertices co-occurring in any edit row. Both induced and noninduced
shore-respecting embedding counts are computable in
`~O(n + s max(1,d)^2 + max(1,p)^(2w/(w+1)))` arithmetic operations
if square matrix multiplication takes O(N^w) field operations uniformly over suitable prime fields. Without
fast multiplication the final term may be replaced with O(max(1,p)^1.5).
All finite integer counts fit O(log n) bits for fixed H; the stated model
is the standard arithmetic bound, not an implementation of fast algebra.
Time includes reading the supplied representation, not recovering it from
an uncompressed matrix. On input including an explicit edge list, include
its reading/conversion cost separately.

**Exact reduction.** Partition the possible right images by base signature.
At most (2^k)^3 assignments of signatures need be considered. With such
an assignment fixed, each edge indicator or absent-edge indicator is an
affine function of the corresponding Boolean edit bit; for noninduced
counting omit absent-edge constraints. To impose left injectivity, sum over
partitions of left pattern roles with coefficient
`prod_B (-1)^(|B|-1)(|B|-1)!`. Indeed the inner image map has coefficient
one when its equality partition is discrete and zero otherwise, by
partition lattice Möbius inversion. In a collision block any opposed
Boolean constraints on one column make that block zero, and repeated
constraints have no effect.

For each block and row class expand its at most three affine factors;
summing over left vertices of that class produces the table value
`C_c(X)`, the number of class-c edit rows containing the subset X of its
at most three proposed right images. This includes X empty (the class
size). Thus a constant number of signed products of table values remain.
The row classes need not be enumerated at every original role, just for
each contracted block. Build all tables by enumerating all subsets of
each edit row of size at most three, and sorting by class and tuple.
Their total size is bounded by O(n+s max(1,d)^2); sorting provides deterministic O(log n) lookups. Uncompressed baseline
edges never enter the tables.

**Right contraction.** Restrict assignments to the prescribed column
signatures and pairwise distinct right images. An atom with a triple
factor can iterate that factor's nonzero entries and its six orderings,
looking up all remaining factors. Otherwise the atom consists of unary
weights and up to three pair factors on the three positions. With no
pair factors, inclusion-exclusion over equalities gives products of
unary sums. With one pair, enumerate it and multiply by the sum of the
third unary weight less its values at the two endpoints. With two pairs,
fix their common center, multiply the two incident weighted sums, and
subtract contributions using the same outer endpoint. These contractions
are near-linear in table size and n. Unused positions, two-column and
one-column motifs are the corresponding shorter cases.

With three pair factors, build a tripartite graph on copies of the right
vertices, one part per position; each factor contributes weighted edges
between its parts. Absorb each vertex's unary weight once into an adjacent
edge factor. The pair tables are defined only on distinct endpoints, so
triangles never identify two images. Weight products sum to the desired
atom. Each of the three edge sets has at most 2p entries. Split vertices
at degree T. Enumerating triangles with a low-degree vertex takes
O(pT) arithmetic steps (assign a unique low-degree witness to avoid
double counting). There are O(p/T) high vertices; the weighted count
in that part is trace of the cube of the symmetric edge-weight matrix
divided by six. Over a field avoid characteristic 2 and 3.
For T about p^((w-1)/(w+1)) this takes O(p^(2w/(w+1))).
For the combinatorial bound use T=sqrt(p), enumerate low-degree wedges,
and enumerate all triples among the O(sqrt(p)) high vertices. Weighted
arithmetic works directly. Exact integer output can alternatively be
recovered from O(log n) small moduli when using uniform prime-field
implementations, or the table and combinatorial version uses exact
integer arithmetic directly. To count image copies rather than labelled
embeddings, divide by shore-preserving automorphisms of H.

**Comparison and barrier.** Paul-Pena and Seshadhri,
[ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.124), already obtain
the sparse triangle exponent for C6 in bounded-degeneracy hosts and use
a weighted wedge shadow and pattern-spasm reduction. The contribution
here is the signed compressed dense-background variant for every fixed
motif with at most three right roles, a dependence on distinct pair
support p rather than edit multiplicity, and no residual treewidth,
bounded-expansion or projected degeneracy requirement. In particular,
it can be near-linear in a compressed representation containing
quadratically many virtual edges. The C6 triangle equivalence for
ordinary sparse hosts is not a novelty claim.

For the converse, take a simple graph X and let each left row of the
bipartite host be an edge of X and its two endpoints the two edits,
with all base bits zero. Every hexagon must use precisely the three
different edges of a triangle and is automatically induced, since
each selected left row has just its two hexagon neighbors. In the
shore-labelled model each triangle gives six embeddings. The transform
has k=1, d=2 and p=|E(X)|, takes linear time, and yields the usual
sparse triangle barrier even with an already supplied decomposition.
Thus removing the triangle term in complete generality would improve
sparse triangle counting, not merely improve recognition. The
subdivision idea originates in prior [bounded-degeneracy work](https://doi.org/10.4230/LIPIcs.ITCS.2020.38).

As a separation of scopes, take q right vertices and q identical edit rows
for each of their unordered pairs. The shadow is a clique, and the
residual includes 1-subdivisions of unbounded cliques and hence does
not have bounded expansion. Here s is of order q^3, p is of order q^2,
and even the combinatorial version is near-linear in compressed input.
With the all-one base the true cross-edge count is of order q^4. This is
an example of the parameter advantage, not a matching lower bound for
algorithms that also exploit the duplicate rows.

**Replay.** Run `python3 verify.py`. The control implementation implements
the reduction and a direct sparse weighted triangle loop to validate the
contraction; the fast weighted threshold backend and asymptotic bound
are proved above, not implemented or benchmarked. Brute force independently
materializes actual adjacencies and enumerates distinct ordered left and
right images. The sources are original development here; priority for
the compressed extension is not asserted.
