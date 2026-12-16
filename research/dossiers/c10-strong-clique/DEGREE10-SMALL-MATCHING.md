# At most 54 strong edges at cap 10 and matching number at most six

The selected subgraph H is a strong clique in a finite simple ambient
graph G. The maximum ambient degree is at most 10, and G has no
ordinary 10-cycle. The matching number k of H is at most six.
The historical calculation below uses an exact finite check. The
[Lean proof](../../../lean/MathProofs/C10StrongClique.lean) now derives the
upper bound independently, including a direct proof for the six-vertex cover.

Use the notation of [the cap-11 argument](DEGREE11-SMALL-MATCHING.md).
The Tutte–Berge set U has u vertices, and d = k−u is the sum of the
component indices j = floor(n/2). A component of index j contributes
at most f(j) = j(2j+1) edges. In addition, the C10-free bounds at
orders 10, 11, 12, and 13 are 37, 42, 47, and 53, respectively,
by Ore, Dirac, and Bondy as proved in the cap-11 note. At most 10u
selected edges meet U.

For k≤5, every index j≤4 costs at most 9j; the only alternative
is k=5, u=0 with one index-five component, which has at most 42
edges. Thus k≤5 gives at most 50. Now let k=6.

* At d=1,2,3, superadditivity gives total at most 53, 50, 51.
* At d=4, if there are two or more positive indices, the internal
  sum is at most f(3)+f(1)=24, so the total is at most 44.
  With one index-four component, 55 edges would require it to
  have at least 35 edges. This forces order nine and all but at
  most one clique edge. It is Hamilton-connected: for every
  distinct choice of endpoints, list the seven middle vertices
  so the one potentially missing pair is not consecutive.
  An exterior vertex with two ambient contacts could close
  such a path to form a 10-cycle, so each exterior vertex
  has at most one contact into the component. Then any
  exterior selected edge fails to be strong to a component
  edge whose endpoints avoid both its contacts. Furthermore
  the only exterior vertices with selected contacts are the
  two vertices of U, because H−U has only this component
  and isolated vertices. There are at most 36+2 edges.
* At d=5 the split bound is f(4)+f(1)+10=49, and the single
  component bound is 42+10=52.
* At d=6 the single component bound is 53; with largest
  index five the split bound is 42+3=45; with largest
  index at most four, f(j)≤9j gives at most 54.

It remains to handle d=0. Now H has the six-vertex cover U.
Write m = |E(G[U])|, b for the number of inside edges not selected,
and r_x = 10 − deg_{G[U]}(x) − |N_H(x) outside U|. These are
nonnegative, and |E(H)| = 60 − m − b − sum_x r_x. If there
were 55 edges, then m + sum r_x ≤ 5. The count of selected
spokes at x is 10 − t_x with t_x = deg_{G[U]}(x)+r_x.

For a G-nonedge xy in U, the two sets of exclusive selected
outside neighbors cannot both have size at least four, by the
explicit 10-cycle in the cap-11 argument. The common ambient
outside-neighbor set therefore has size at least
min(10−t_x,10−t_y)−3 = 7−max(t_x,t_y).

The finite check lists all labelled six-vertex graphs with m≤5
and all six-part nonnegative integer vectors with sum at most
5−m. For each of the 37,730 configurations it finds a 5-cycle
of inside nonedges whose five lower bounds, sorted as
L_1≤…≤L_5, satisfy L_i≥i. Assign distinct outside witnesses
in this order: before step i at most i−1 vertices have been
used, so at least one candidate remains. Subdividing the five
nonedges by these five distinct witnesses gives an ordinary
10-cycle, a contradiction. The check is `python3 check_cap10_cover.py`.
