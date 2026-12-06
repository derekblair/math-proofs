# Degree 9: seven-cover and larger-component reductions

This supplement to [DEGREE10.md](DEGREE10.md) rules out some
degree-9 violations of the sharp C8-free strong-clique bound.
It does not settle degree 9. The paper reductions and exact
censuses are not end-to-end Lean.

Use the same old set $U$, exterior set $I=V(H)-U$, graph $H$
of the strong clique, and maximal Tutte–Berge witness with
$d=7-|U|$. Write $N_x=N_H(x)\cap I$ and $S_x=N_G(x)\cap I$.

## All seven-cover cases

For $d=0$, use padded slacks $e_x$ from DEGREE12. Write
$L_x=9-\deg_{G[U]}(x)-e_x$ and $U_x=9-\deg_{G[U]}(x)$ so that
$|N_x|\ge L_x$, $|S_x|\le U_x$, and $|S_x-N_x|\le e_x$.
The exclusive-set bound on an old nonedge $xy$ gives the
following certified lower bounds for two distinct intersections:
$D_{xy}=\max(0,\min(L_x,L_y)-2)$ for $|S_x\cap S_y|$ and
$A_{xy}=\max(0,\min(L_x-e_y,L_y-e_x)-2)$ for
$|N_x\cap N_y|$. Both follow by choosing the small exclusive
side and, for the true intersection, removing at most the
other side's extra slack. For any anchor $b$ distinct from
$x,y$, improve either lower-bound matrix entry by the sum of
its two anchor entries minus $U_b$. This is a set-union bound
inside $S_b$, and may also give bounds on present old edges.

There are two more lower-bound updates for a missing old
pair $a,h$. Assuming $|S_h\cap S_a|\le k$, there are at least
$L_h-k$ points in $N_h\setminus S_a$, all adjacent to all at
least $L_a-k$ vertices of $N_a\setminus S_h$. At least
$A_{ab}-k$ of that latter set are also in $N_b$. If these
three lower bounds are at least 2, 4, and 2, choose the
two $p_1,p_2$ and four $i_1,i_2,i_3,i_4$, with $i_2,i_3$ in
$N_b$. They give the simple C8
$a-i_1-p_1-i_2-b-i_3-p_2-i_4-a$.
This improves $D_{ah}$ to at least
$1+\min(L_h-2,L_a-4,A_{ab}-2)$.
Alternatively, if the bounds are at least 1, 2, and 1, and
some distinct fourth old $c$ has $D_{ac},D_{bc}\ge4$,
take one $p$ and two $i_1,i_2$ with $i_2\in N_b$.
Choose $j_1\in S_b\cap S_c$ avoiding $p,i_1,i_2$ and
$j_2\in S_a\cap S_c$ avoiding $i_1,i_2,j_1$ (it cannot
equal $p$). Then
$a-i_1-p-i_2-b-j_1-c-j_2-a$ is a C8. This improves
$D_{ah}$ to at least $1+\min(L_h-1,L_a-2,A_{ab}-1)$.
The same updates apply with $a,h$ swapped. Each update
preserves a genuine lower bound, even using earlier updates.

Test cyclic old orders of lengths 4,5,6,7. All missing edges
in the order require subdivision, and present edges can also
be subdivided when enough distinct exterior vertices are
certified. Choose the needed optional edges with highest
certified lower bounds first, then use the same increasing
greedy test as DEGREE12. All slack tuples can still be padded
to sum $m-1$ (where $m$ counts missing old edges) because
a larger slack lowers $L$ and the initial true intersections,
while leaving $U$ unchanged. The search covers 12,411,811
graph/slack tuples and leaves exactly 22 rows on the following
three complement masks (lexicographic pair bits).

- **32703 and 32767:** There is a $K_4$ old core (3–6)
  and a light isolate $q$. Its weight is at most three,
  and every core weight is at most four. Thus each core
  shares at least three exterior neighbors with $q$.
  These four common sets lie inside $S_q$ of size at most
  nine, so some two intersect. Put their two core olds in
  the middle of a spanning $K_4$ path, subdivide the middle
  edge with the intersection, and close the ends via $q$
  and two distinct other exterior middles. At least three
  choices per end suffice for the distinct assignment.
- **16382:** There is a zero-slack $K_4$ (3–6) and a
  light old $q=2$ adjacent only to old 6 in the core. It has
  weight at most three. The other three core olds each
  share at least four exterior neighbors with $q$, inside
  $S_q$ of size at most eight. Two of the three sets
  intersect. Use that pair as the first edge in a
  spanning $K_4$ path and subdivide it at their intersection.
  Use the remaining nonneighbor of $q$ as the far path
  end and close the ends through $q$ and two other distinct
  exterior middles. This again produces a C8.

Thus no degree-9 violation can have seven old vertices.

## Split positive components at all d at least three

A violation at degree 9 needs $C=|E(H[I])|\ge9d-20$.
Use the component-index caps from DEGREE11, the hereditary
safe-bridge exclusions at orders 9,11,13 from DEGREE10 and
its partial packet, and the seven-vertex component port cut
above 12 edges. For a split of positive indices, the only
possibilities not excluded by scalar caps at $d=5,6,7$ are:

- $d=5$: $4+1$, $3+2$, $3+1+1$. The first requires at least
  22 edges in the order-nine component, forbidden by the
  earlier order-nine bridge test (which already excludes 20).
  The other two require at least 15 and 19 edges in a
  seven-vertex component, respectively.
- $d=6$: $5+1$, $4+2$, $3+3$, $3+2+1$. The first two
  force at least 31 edges on order eleven or 24 on order
  nine, respectively, excluded earlier. The last two
  require at least one seven-vertex component with at
  least 17 edges.
- $d=7$: $6+1$, $4+3$, $3+3+1$. The first forces at
  least 40 edges at order thirteen, excluded earlier.
  The others force a seven-vertex component with at
  least 19 edges.

Each indicated seven-vertex component forbids a disjoint
H-edge; another positive component supplies one, a contradiction.

At $d=4$, the only potentially large split patterns are
$3+1$, $2+2$, $2+1+1$. The first requires a seven-vertex
component with at least 13 edges and is excluded by
the ports. The last requires a $K_5$ and two $K_3$;
already one pair $K_5+K_3$ is excluded. At $d=3$ the splits
are $2+1$ and $1+1+1$ (the latter three triangles). A J5
component with at least seven edges and a triangle were
already excluded at degree 10.

The new exact checker enumerates all nine connected
factor-critical five-vertex types. It tests all three
5+3 cases not covered earlier, the one 3+3+3 case and
all 16 unordered 5+5 pairs of edge sum at least 16.
A set of cross edges must hit each four-edge bridge clause
for two H-edges in different components. A C8 using known
internal edges forbids the subset of cross edges it uses.
Branch on an unmet bridge clause, pruning the forbidden
subsets. All checks return zero. Ignoring extra G-edges
within the components is a relaxation, not an assumption.

## Single positive components at d=5,6

The only remaining large index cases at d=5,6 must have
a single factor-critical component of orders 11 and 13
with edge floors 25 and 34. (A smaller index alone
cannot reach either floor.) H is K6-free by the universal
K6 reduction; use the hereditary necessary safe-bridge
condition. An absent edge cannot be a G-bridge if one
endpoint already has nine H-edges in the induced
restriction, so the checker need only permit individually
C8-safe edge additions at endpoints of H-degree at most
eight. This is still a relaxation of the simultaneous
completion condition and is preserved by induced deletion
from the actual host.

Apply the Dirac/Bondy deletion cap as in DEGREE10. The
edge floors starting at order seven are
$9,12,16,20,25$ and $7,10,14,18,23,28,34$ in the two
runs. The canonical full adjacency words preserve
exact isomorphism. Factor-criticality is tested only
at the last stage, not assumed after deletion.
The 76 and 1 candidates at the respective terminal
orders all fail factor-criticality. This closes all d=5,6.

## Single positive component at d=7

A violation needs at least 43 edges on the unique order-15
positive component. There is a sharper deletion cap on
orders 13 through 15: every C8-free, K6-free graph on these
orders has a vertex of degree at most five.

Suppose instead its minimum degree is at least six.
If disconnected, every component has at least seven
vertices, so some component has exactly seven and is a
clique. If connected but not 2-connected, its two end
blocks each have at least seven vertices (a vertex other
than the cut vertex has all neighbors within its block).
Seven would be a clique, so both blocks have exactly
eight vertices and share one cut vertex. The other
seven vertices of either block induce minimum degree
at least five, hence are Hamiltonian-connected by Ore's
degree-sum criterion. A spanning path between two
neighbors of the cut vertex then closes a C8.

In the bipartite case both sides have size between six
and nine. On one side pick four vertices. Their neighbor
sets have size at least six on at most nine vertices,
so each pair intersects in at least three. The sum of
the six intersection sizes is at least 21: the total
multiplicity is at least 24, and the minimum of
$\sum_j\binom{m_j}{2}$ over nine positions with that
total is attained by six threes and three twos. Thus one
pair intersects in at least four. Choose a cyclic order
of the four vertices with that pair consecutive, and
choose distinct middle vertices using three bounds of
three and one of four. This gives C8.

Finally, for a 2-connected nonbipartite graph, Dirac's
circumference bound gives a cycle of length at least
$\min(n,2\delta)\ge12$. The minimum degree is at least
$(n+2)/3$, so [Brandt–Faudree–Goddard, Theorem 1.7](https://people.computing.clemson.edu/~goddard/papers/weakpanFinal.pdf)
gives all cycle lengths from the girth (three or four)
through the circumference. Again C8 is unavoidable.

The sharper cap gives the necessary edge floors at
orders 7 through 15:
$7,10,14,18,23,28,33,38,43$.
Reusing the hereditary safe-bridge scan finds six
representatives at order 13, one at 14, and none at 15.
This closes $d=7$ along with the split cases above.

## Replay and exact scope

Compile weighted_degree9.cpp, split_components9.cpp, and
component_degree9.cpp in C++17 without disabling assertions.
Run the first two without arguments and component_degree9
with 5, 6, and 7. Compare the included logs. This packet does
not claim the full degree-9 bound, the smaller-degree
range, priority, or a complete Lean proof.
