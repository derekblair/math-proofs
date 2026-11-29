# Threshold 17 and equality at 18

This strengthens the [threshold-18 proof](C8-THRESHOLD.md) in
the same model and with the same corrected matching input.
The bound $7\Delta-21$ holds for $\Delta\ge17$. The extremal
edge sets are hairy $K_7$ at $\Delta\ge18$.
This is paper plus exact C++17 replay, not a full Lean result.

## Reduced matching cases

For $2\le d\le6$, convexity in the previous proof gives the
threshold $\max(15.5,16.5)\le17$. For $d=7$ the witness
$U$ is empty. If each component has $t_C\le6$, the convex
component bound is at most (6(13)+3=81): transfer units
among components toward the cap 6, using total at most 7.
Otherwise one component spends all 7 units and has at most
15 vertices. With at least 99 edges it must have 15 vertices
and at most six missing edges. Delete one endpoint of each
missing edge to retain a clique on at least nine vertices,
which contains $C_8$. So $d=7$ is below the bound at 17.

For $d=1$ and a violation at 17, write $m_G=|E(G[U])|$,
$m_H=|E(H[U])|$ and $s_x=\Delta-\deg_H(x)$.
The incident-edge count gives $\sum_x s_x+m_H\le6$.
Let $d_x=\deg_{G[U]}(x)$ and $t_x=\Delta-|N_x|=d_x+r_x$.
Here $r_x=s_x-\deg_{G[U]\setminus H[U]}(x)\ge0$, whence
$\sum r_x\le6-(2m_G-m_H)\le6-m_G$. A connected
four-set in the complement with $\sum t_x\le7$ supplies the
four-vertex tree in the preceding proof, with at least four
common neighbors, hence $C_8$.

The six-cover replay enumerates the 15-bit graph mask with
$m_G\le6$ and all six-part weak compositions of (6-m_G).
Using the maximal sum suffices: increasing slack cannot make
a fixed four-set lighter. It checks 94,640 graph/weight pairs.
The only 70 weak pairs have $m_G=6$, all degrees two and
zero residual slack. In those cases $m_H=m_G$, all
$s_x=0$, and $N_x=S_x$ has size 15 for every old vertex.
On any missing edge, both exclusive sets have the same size
and hence both have size at most two. The complement has a
connected four-set (the six vertices cannot split into
components of at most three across just six original
edges). Its tree now yields at least $15-3\cdot2=9$
common neighbors. This also excludes $d=1$.

## Seven-cover patterns with lower slack

Use the same complement $F$, $m,a_x,g_x,e_x$ and cycle
features as in the threshold-18 proof. At 17, call a vertex
heavy for $e_x\ge7$. A light endpoint of an edge of $F$
has $g_x+e_x\le11$, giving four common neighbors for each
light-light missing edge. If there is at most one heavy
vertex (h), its incident missing edges have at least
$10+a_h-m$ common neighbors. If this is at least two,
assign those edges first; if not, $F-h$ retains at least
nine edges on six vertices and contains a light $C_4$.
If $m\ge18$, there are at most two heavies because the
slack sum is at most 20. Delete two vertices containing the
heavies, leaving at least seven edges on five vertices and
again a light $C_4$.

It remains to treat two heavies and $15\le m\le17$.
The common-neighbor contribution from each endpoint is bounded
below by $9+a_x-e_x$; use the minimum over the endpoints.
For length 7 or 6 patterns the number of missing edges is
one or two. In all three cases below every missing edge has
at least two choices, so only the all-missing 4-cycle
needs extra care. An endpoint on that 4-cycle has $a_x\ge2$.

* $m=15$: Heavy slacks are both seven. Every endpoint on the
  4-cycle supplies at least four choices.
* $m=16$: Heavy slacks are at most eight, and at most one is
  eight. Only edges incident to that vertex may have fewer
  than four choices. There are at most two; assign them first.
* $m=17$: Every vertex has $a_x\ge2$, since deleting it
  leaves at most 15 edges. If one heavy has slack seven, only
  the other can be problematic (slack at most nine, hence
  at least two choices). Otherwise both slacks are eight.
  Their incident-edge union has at least seven edges because
  the other five vertices hold at most ten. One therefore has
  $a_x\ge4$, providing at least four choices on its side.
  Every problematic edge is incident to the other heavy,
  so again at most two are assigned first.

In every case the threshold-18 mask census supplies the
cycle pattern with enough distinct middle vertices.

## Equality at 18

The $d\ge2$ inequalities are strict at 18, including
the strengthened $d=7$ bound. For $d=1$ an equality
case at 18 has the same six-slack budget as a strict
violation at 17; the six-cover argument still works
because the required common-neighbor threshold only improves.
For $d=0$ and a nonempty complement, equality allows
$\sum e_x\le m$. Decreasing one positive coordinate if
needed gives an auxiliary vector of sum at most (m-1).
The actual lower bounds at 18 dominate the bounds at 17
for the auxiliary vector, so the new seven-cover argument
forces a cycle. Thus $G[U]=K_7$, and the earlier equality
classification applies.

Replay: compile and run `six_cover.cpp` as C++17 along with
`mask_census.cpp`. No claim is made for degrees at most 16
or for formal verification of the full proof in Lean.
