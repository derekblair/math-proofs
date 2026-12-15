# Sharp C8-free strong-clique bound at degree 11

The sharp bound $7\Delta-21$ now holds when $\Delta\ge11$,
and every equality strong-clique edge set at $\Delta\ge12$ is
hairy $K_7$ on its endpoints. The host need not itself be hairy
$K_7$. This is an independently audited paper proof with exact
finite checks, extending [the degree-12 proof](DEGREE12.md).
It uses the same pinned corrected CCKP matching lemma, and is
not an end-to-end Lean proof. The range $\Delta\le10$ is not claimed.

Use the notation of the preceding proof. Choose a maximum-cardinality
Tutte–Berge witness $U$ among all minimizers of
$|U|+\sum_J\lfloor |V(J)|/2\rfloor$, where $J$ ranges over components
of $H-U$. Every component then has odd order and is factor-critical
(deleting any vertex leaves a perfect matching). Otherwise an even
component admits a vertex $v$, or an odd non-factor-critical component
admits a deficient vertex $v$, with
$1+\nu(J-v)\le\lfloor|V(J)|/2\rfloor$. Moving $v$ and a Tutte–Berge
witness of $J-v$ into $U$ does not increase the objective and
increases $|U|$, a contradiction.

## Witnesses with at most three old vertices

Use [Woodall's bounds](https://doi.org/10.1007/BF01902497) as stated
in [Li–Ning, Theorem 1.1](https://arxiv.org/html/2102.03855#S1).
At order $8\le n\le13$, apply it with parameter $n-8$ to bound
edges in a C8-free graph by $21+\binom{n-6}{2}$. For orders 14
and 15 the low-degree deletion bound of DEGREE12 gives caps
48 and 55, respectively. Thus the component-index caps at
indices 0 through 7 are $0,3,10,21,24,31,42,55$. They are
nondecreasing and superadditive for sums up to seven. For $d=5,6,7$
they are at most $11d-21$, excluding violations.

At $d=4$ a violation requires exactly $C=24$. Summing indices shows
this is either a $K_7$ and a disjoint $K_3$, or a nine-vertex component
with 24 edges. The latter is a $K_7$ and a $K_3$ meeting at one vertex,
by the following short classification. If a C8-free nine-vertex
graph with 24 edges had minimum degree at least three, every deletion
would have minimum degree at least two. The [Erdős bound, Theorem 1.2
as restated by Li–Ning](https://arxiv.org/html/2102.03855#S1), gives
at most 19 edges on each non-Hamiltonian eight-vertex deletion.
All degrees of the original graph would then be at least five,
contradicting Dirac and Bondy as in DEGREE12. Delete a vertex of
degree at most two. Since the eight-vertex cap is 22, the degree
is exactly two and the deletion has 22 edges. Ore's criterion
gives a nonadjacent pair of degree sum seven, with the remaining
six vertices a clique. If both degrees are at least two, their
neighborhood union has size at least four, and one can choose
disjoint neighbor pairs for them. Insert the two vertices on
those two disjoint clique edges of a Hamiltonian cycle in $K_6$.
That would give a C8. Thus the pair has degrees one and six,
so the deletion is $K_7$ with a pendant vertex. The degree-two
vertex that was deleted cannot see two $K_7$ vertices; a spanning
path would close a C8. It sees the pendant vertex and its hub:
if its clique neighbor differs from the hub, a length-five path
between the distinct clique vertices yields an 8-cycle with the
three remaining edges. This proves the classification.

In both tight configurations there is an H-edge disjoint from $K_7$.
Any vertex outside $K_7$ has at most one neighbor in it, because
two would close its spanning path. The disjoint edge's endpoints
cannot cover all clique edges, violating strong adjacency.

## Four old vertices

Here $d=3$ and a violation needs $C\ge13$. At $C=13$ the old H-degrees
are all 11 and $G[U]$ is empty (full H-degrees forbid extra old G-edges);
then $N_x=S_x$ all have size 11. On each missing pair the two equal-size
exclusive sets have size at most two, and a tree gives at least five
shared $I$ neighbors. This gives $K_{4,4}$ and a C8.

At $C\ge14$ the positive component indices cannot split (maximum 13
if they do). There is a single positive component $J$ of order seven,
and it is factor-critical by the witness choice. If $C\ge17$, use
the earlier dense-component cut. For $C=14,15,16$, exhaust the
connected factor-critical seven-vertex graphs with those edge counts.
For a vertex outside $J$, its mask of neighbors in $J$ cannot
contain both endpoints of a simple length-six path in $J$;
otherwise it closes a C8. For adjacent vertices $x,y$ outside $J$,
their two masks cannot contain cross-endpoints of a simple length-five
path in $J$; their two contacts and the edge $xy$ would close a C8.
If $xy$ is an H-edge, its two masks must also cover all H-edges of $J$.
The exact replay finds no such mask pair on any of the 184,929
component graphs. With no H-edge disjoint from $J$, at most
$21+4\cdot7$ H-edges are possible, fewer than the 57 needed.

## Five old vertices

Here $d=2$; put $m=|E(G[U])|$. A violation requires
$C\ge m+2$ from the counting identity of DEGREE12.
If $m\ge7$, then $C\ge9$ and the only positive component $J$ is
a $K_5$ missing at most one edge. It is Hamiltonian-connected:
with any chosen distinct endpoints, some order of the three
middle vertices avoids the one missing pair. Also every vertex
cover of $J$ has size at least three. Call an outside vertex rich
if it has at least two neighbors in $J$.
If some old $u$ is not rich, it still has $|N_u|\ge6$
because $r_u\le8-m\le1$ and its old degree is at most four.
At least two distinct H-neighbors of $u$ are outside $J$,
and each is rich: with $u$ its mask must cover every H-edge of $J$.
Their outside path of length two via $u$ closes an 8-cycle using
two distinct contacts in $J$ and a Hamiltonian path in $J$.
If all olds are rich, use any two-edge path in $G[U]$, which
exists since $m\ge7$, and close it in the same way.

When $m\le6$, the small-cover tests leave exactly 75 labeled
graph/slack pairs. Each is $K_4$ and an isolated old vertex $q$
with $m=6$ and at least two core vertices $a,b$ of $t=3$.
All core weights are at most five and $t_q\le2$ from the slack
budget. Thus $a$ and $b$ each have at least six common exterior
neighbors with $q$, out of $|S_q|\le11$, and share one of those
neighbors $z$. Use a spanning path $c,a,b,d$ in $K_4$ and
subdivide its middle edge by $z$. The end vertices $c,d$ each
have at least four common exterior neighbors with $q$; choose
two distinct ones avoiding $z$ to close the 8-cycle through $q$.

## Six, seven old vertices, and equality

At degree 11 the previous exact small-cover tester at $d=1$ rules
out all 10,529,792 graph/slack pairs, and the weighted seven-cover
tester at $d=0$ rules out all 12,411,811 graph/slack pairs on the
1,043 nonempty complement orbits. The graph transfer and the
greedy sufficient lower-bound condition are unchanged.

For equality at $\Delta\ge12$, the component caps are strict for
$d\ge4$. At $d=3$ equality implies $C\ge3\Delta-21\ge15$, covered
by the factor-critical or dense-component test. For $d=1,2$ the
equality slack budgets at $\Delta\ge12$ are no larger than the
strict budgets at 11, while all lower bounds on common neighbors
improve. The residual five-cover constructions still apply;
for $m\ge7$ we still have $C\ge m+2$ and the same richness argument.
For $d=0$, as in DEGREE12, decrease one positive slack coordinate
if needed for a nonempty complement to meet the strict budget.
The actual pair lower bounds dominate those tested at 11.
Thus $G[U]=K_7$ and the baseline equality conclusion follows.

Replay: compile factor_ports.cpp, small_cover.cpp and weight_cover.cpp
as C++17. Run factor_ports with no arguments, small_cover with
arguments 11 11, and weight_cover with argument 11. Check the
corresponding -11.log outputs. Exact arithmetic and the graph arguments
were separately audited; no end-to-end Lean result or priority claim.
