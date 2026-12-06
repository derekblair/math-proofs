# Exact triangle counts with a small marked edge set

Let an undirected simple graph be supplied as n vertices and m weighted
edges, and let T be any supplied set of t marked edges. We seek the sum
of the products of the three edge weights over triangles containing at
least one marked edge, counting each triangle once. In particular, if T
intersects every triangle, this is the complete weighted triangle count.
Write S for endpoints of marked edges and M for the number of input edges
incident to S. There is a deterministic algorithm with arithmetic time

    ~O(n + m + M max(1,t)^((w-1)/(w+1))),

for any available square matrix multiplication bound O(N^w) over the
working field, w in [2,3]. Use a field of characteristic not 2 or 3; with
polynomially bounded integer weights, alternate prime fields and CRT can
recover the exact signed integer result with polylog overhead when using
uniform fast field arithmetic. The threshold scheme is exact; it does not
sample or approximate. t=0 is immediate. By taking T all edges we recover
the usual sparse exponent, not a new unparameterized triangle bound.
The promise of a small T is supplied, not discovered.

## Partition and complexity

A triangle counted by the problem uses two vertices in S and hence no
edge disjoint from S. After a linear input pass discard all such edges.
Let D>=1 and let H be the set of vertices with marked degree >D. Thus
h=|H|<=2t/D. The following disjoint classes exhaust the counted triangles.

1. A marked edge has an endpoint outside H. For every such edge, scan the
   neighbors of one chosen outside-H endpoint. Look up closure and count
   the triangle only if this edge is the least eligible marked edge by a
   fixed ordering. Every scanned vertex owns at most D marked edges, so
   total work is O(MD) up to a log factor for sorted adjacency lookup.
2. All three vertices lie in H. Compute the weighted trace-of-cube divided
   by six in G[H], then subtract that of (G minus T)[H]. This counts each
   triangle using any number of marked edges exactly once, even if T is
   not a transversal. Cost O(h^w).
3. Exactly two vertices lie in H and there is no eligible marked edge
   from case 1. Thus the unique marked edge is the H-H edge, and the
   other two are unmarked. For each outside-H apex v let x_v be its vector
   of unmarked incident weights toward H. Only entries of the sum of
   outer products x_v x_v^T indexed by marked H-H edges are needed; dot
   them with the corresponding marked weights.

For case 3, choose Q=max(1,ceil(h^((w-1)/2))). If an apex has <=Q
nonzero incident entries, enumerate its pairs at total cost O(MQ).
The other apices number at most M/Q. Collect blocks of at most h such
vectors, padded to length h as needed, and compute the Gram matrix for
each block by one square multiplication. Each block is read and consumed
before the next; the cost is O(h^w+(M/Q) h^(w-1)), including construction
and summation. Thus the total is

    ~O(n + m + MD + h^w + M h^((w-1)/2)).

Take D=ceil(t^((w-1)/(w+1))). Then h=O(t^(2/(w+1))), the second and
last terms involving M each cost O(M t^((w-1)/(w+1))), and h^w has the
same upper bound because M>=t. If h=0 the matrix cases vanish. Polynomial
weights do not require outputting the list of triangles or per-edge counts.

## An explicit asymptotic separation

Start with a five-cycle blowup with q vertices per part and all edges
between consecutive parts. Add a clique on r=floor(q^(2/3)) vertices in
one part and mark precisely the clique edges; weights are arbitrary
nonzero integers of polynomial magnitude. The blowup template is
triangle-free, so the mark is a certified cover. Here m=Theta(q^2),
M=Theta(q r), and t=Theta(r^2). This gives

    ~O(q^2 + q^(5/3+(4/3)*(w-1)/(w+1))).

At w=2.372 this is below q^2.210. Every marked edge has 2q common
neighbors even without counting clique vertices: list-based methods
must output Theta(q r^2)=Theta(q^(7/3)) different weighted overlapping
triangles, and one intersection scan per marked edge inspects that many
candidates. Generic square multiplication takes O(q^w) and the generic
sparse AYZ bound is ~O(q^(4w/(w+1))); these are comparison upper bounds,
not lower bounds on all other algorithms.

The graph contains complete bipartite graphs K_{q,q}, so its arboricity,
treewidth, and density are not bounded. Even deleting o(q) vertices
cannot make it bipartite because the remaining blowup parts still
contain a five-cycle. For the previous compressed motif application,
use the incidence subdivision with one row of size two per shadow
edge: no bounded-expansion promise then follows (the original dense
shadow is a depth-1 shallow minor), and p is the shadow's edge count.
Every weighted tripartite triangle atom projects onto the original
shadow; marks lift to that support with constant fan-out. Hence the
same bound can replace the generic triangle term for these atoms.
A supplied template coloring certifies T in linear time: choose a
triangle-free template and mark anything not admitted by its crossing
relations; provided allowed edges are preserved in the template, a
triangle cannot consist entirely of unmarked edges.

## Prior comparison and replay

Bader et al. [CETC 2025](https://doi.org/10.3390/a18110685), §4, already
give triangle cover edges and intersection-based counting, including the
BFS/parity cover. The contribution here is the cover-parameterized
marked-degree/apex-degree algebraic algorithm, not the cover definition
or basic enumeration. Alman and Vassilevska Williams
[2026](https://arxiv.org/abs/2610.06783) handle specified entries of thin
products, a related different regime; the bound here holds for arbitrary
marked sets without a thin-middle assumption and no novelty beyond the
stated analysis is asserted. [Fully sparse multiplication](https://arxiv.org/abs/2309.06317)
is a different output-sensitive target and addresses the distinction
between sparse output and sparse masks. No claim is made to improve
unrestricted triangle bounds or establish an optimum parameter exponent.

Run python3 marked.py. It independently matches brute-force signed sums
on all 729 marked-mask four-vertex patterns with nine threshold pairs and
on 250 mixed larger graphs with ten pairs each. The executable uses
exact integer Strassen matrix products (exponent log2(7)); the faster
exponents are black-box algebraic consequences, not implemented or benchmarked.
