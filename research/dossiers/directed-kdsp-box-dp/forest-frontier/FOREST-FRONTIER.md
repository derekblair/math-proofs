# Directed k-DSP via a weighted forest of support overlaps

## Statement and scope

In a directed graph with strictly positive real arc weights, obtain
the exact original source–target shortest-path DAG D_i for each of
the k labels. Write S_ij=V(D_i)∩V(D_j) and let H be the undirected
graph of pairs with S_ij nonempty. From the original capped
source-distance potentials π_i define μ_ij as the maximum number
of shared vertices on any one level of π_i−π_j. Distances and equality
tests use the same exact comparison/addition model as
[Cao–Qi–Wang](https://arxiv.org/html/2611.34013v1#S11).

For any spanning forest T of H there is an exact deterministic
algorithm with running time, after reading the input,
    (n+1)^k · 2^Λ(T) · poly(n,k),
    Λ(T) = sum_{e in T} μ_e + sum_{e in H\T} |S_e|.
Use a maximum-weight spanning forest with edge weight |S_e|−μ_e
to minimize Λ. In particular, if H is a forest and μ_e=O(log n)
on its edges, this gives n^{O(k)} even for large cyclic support unions.
More generally it gives that exponent whenever the minimum Λ is
O(k log n). Reject coincident terminals of different commodities,
handle k=0 directly, and include a same-label s=t as one forced
vertex. This is a recognizable fast class, not an unrestricted
answer to the linear exponent question.

## Scheduling and frontier memory

2-color T. A color-zero label is processed along its original
path; color one is processed in reverse, from target to source.
For a kept edge e=(i,j), orient indices with i in color zero and
j in color one and use δ_e=π_i−π_j. On each forward D_i arc,
δ_e is nondecreasing because π_i increases by its weight and
π_j increases by at most its weight. On each reverse D_j arc,
the same δ_e is nondecreasing, by the reversed version of that
inequality. No monotonicity is needed for dropped edges.

A state has one next-unprocessed vertex x_i per label, or DONE.
When comparing levels, DONE has formal value +∞. A live token
i may be selected if for every incident kept edge e=(i,j),
δ_e(x_i)≤δ_e(x_j); use the same δ_e regardless of which endpoint
is currently considered. Such a token always exists if any is
live: a strict comparison blocks only the later endpoint, and
the strict blocked-by arcs live on a forest, hence contain no
directed cycle. The algorithm can take the first eligible token
in a fixed label order, not guess a schedule.

Store for each kept edge e the subset of shared vertices already
consumed by either label **at just the current minimum**
m_e=min(δ_e(x_i),δ_e(x_j)). If both are DONE the subset is empty.
For a dropped edge keep every already consumed shared vertex
until both endpoints finish. Initial sets are empty.

The invariant for a kept edge is that all previously consumed
shared vertices had level at most m_e, and the memory is exactly
the used subset at level m_e. When eligible i consumes a vertex
v, its level equals m_e for every incident kept edge (whether
or not v itself is shared). Choose the next oriented D_i arc, or
mark DONE after consuming the designated end. Each new m_e is at
least the old one. If the minimum increases then drop the entire
old subset and the newly consumed vertex. If it does not change,
insert v when shared; otherwise leave this subset unchanged.

Before consuming v, reject if it is a terminal of a different
label or appears in any incident memory. On a kept edge, future
consumed vertices are at least the pair minimum, so a previously
consumed vertex that was forgotten at strictly below the minimum
cannot collide. On dropped edges the check is exact all history.
Vertices shared by three or more labels are handled pairwise,
so no multiplicity assumption is needed on the dropped-edge side.
Each individual label path cannot repeat vertices since its
oriented support is acyclic. Terminal reservation is optional
for correctness, but safe and included in the test.

Compute the reachability DP on the finite states by accepting
the all-DONE state; store parents to produce paths. A successful
sequence yields genuine disjoint original shortest paths, reversing
color-one outputs. Conversely from any fixed valid solution and
the current prefixes, take the canonical eligible token, follow
its next arc in that solution and consume it. No valid collision
check fails, and the invariant update is forced. The process
continues until all labels finish. Completeness does not prescribe
which label must traverse its path first overall.

There are (n+1)^k positions. For each kept edge the shared level
bucket is fixed by the positions and has at most μ_e elements,
hence at most 2^μ_e possible subsets. Dropped edges have at most
2^|S_e| possibilities. Each step branches on at most n outgoing
arcs after the standard parallel normalization, and maintains
only a polynomial number of bits. On positive real weights the
scores may be sorted and replaced by ranks for bookkeeping; this
does not change comparisons or equality. On positive integer or
rational inputs the proof likewise uses exact arithmetic, with
the usual polynomial bit overhead for shortest distances.

## A cyclic support family stressing two earlier parameters

For m=k−1≥2 leaves and an integer N≥2, create distinct vertices
a_i,p_{i,1},...,p_{i,N}=b_i,c_i for each leaf i. The center
source and target are s,t. Unit center arcs are s→a_i,
a_i→p_{j,h} for i≠j, p_{j,h}→c_l for all j,h,l, and c_l→t.
A direct s→t arc of weight four can be added. The center
distance is four; on the three interior center layers its
potential is respectively one, two, three. Leaf i has pair
(c_i,b_i), arc c_i→a_i of weight 4N, and the full a_i→...→b_i
strand in N arcs each of weight two. The leaf path is unique:
a diversion through any center arc to another strand or to a
c_l must pay another 4N return before reaching its own target,
more than the entire intended forward strand. Taking c_i→t
directly is a dead end for that leaf. These are all arcs.

The original exact support intersection graph is a star. Every
leaf vertex is shared with the center, yet along each leaf's
pair-level coordinate all N+2 shared levels are distinct.
All internal vertices lie in one strongly connected component
of the original support union. Its group count for tight
potentials feasible on the union is ≥m: for two leaves i,j,
both requests force forward strand increments of 2N on their
a→b strands, but the two center arcs a_i→b_j and a_j→b_i impose
only one each. Summing violates feasibility if both tight
requirements are in one group. Thus SCC size and original group
count can be large at μ_e=1. The direct center arc yields YES;
omitting it yields NO because leaves use all internal vertices.
This demonstrates separation of original-union geometric
parameters; it does not claim separation from all possible
witness-aware trims, which can be strong here.

Run python3 forest_check.py for exact shortest-support Dijkstra,
comparison with brute path enumeration on small graphs, genuine
ties and cyclic overlap controls, and the large cyclic stars.
FrontierMemory.lean checks pair-level history and the abstract
exported sink lemma. The full shortest-path algorithm and graph
argument are paper, not end-to-end Lean.
