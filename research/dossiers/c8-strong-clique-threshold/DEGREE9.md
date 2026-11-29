# Sharp C8-free strong-clique bound at degree 9

For every finite simple C8-free graph of maximum degree at most
`Delta >= 9`, the strong-clique number is at most `7 Delta - 21`.
The hairy K7 realizes equality. This is a paper proof with exact
C++17 checks, **not** an end-to-end Lean proof. Neither degrees
7–8 nor uniqueness at degrees 9–10 are asserted.

The matching input and prior literature are identified in
[C8-THRESHOLD.md](C8-THRESHOLD.md). Use [DEGREE10.md](DEGREE10.md)
above degree 9. At degree 9, [DEGREE9-PARTIAL.md](DEGREE9-PARTIAL.md)
covers `d=0,5,6,7` and the split large components;
[DEGREE9-OLD-AND-PORTS.md](DEGREE9-OLD-AND-PORTS.md) covers
`d=1,3,4`. Below is the last case, `d=2`.

## Five old vertices: exact reduction

Let H be the graph with the strong clique as its edge set, U a
maximum-cardinality Tutte–Berge minimizer, and I = V(H) minus U.
Here |U|=5. The components of H[I] are factor-critical and their
indices (half of one less than the order) sum to at most two.
The nonisolated part J of H[I] is empty, a triangle, two disjoint
triangles, or a connected factor-critical graph on five vertices.
In the last case its minimum degree is at least two: a vertex of
degree one would be stranded when its neighbor is deleted. Thus the
possible edge counts C of J are 0, 3 and 5–10 (including the
two-triangle alternative at C=6).

Write M=G[U], m=|E(M)|, b=|E(M) minus E(H[U])| and
d_x=deg_M(x). For each old x, put N_x=N_H(x) intersect I and
r_x=9-d_x-|N_x|. These slacks are nonnegative. The identity

    |E(H)| = 45 - m - b - sum_x r_x + C

follows by adding the old–exterior H-edge counts, the m-b
old H-edges and the C interior H-edges. A violation has at least
43 edges, so m+b+sum r_x <= C+2.

For any actual chart M, pad r coordinatewise to a vector e of sum
C+2-m and put t_x=d_x+e_x. The overlap, tree and cycle tests of
[DEGREE9-PARTIAL.md](DEGREE9-PARTIAL.md) are sufficient from these
weaker bounds. If they reject a padded row, the actual graph
would contain a C8. The generator finds no weak row at C=0 or 3.
For every remaining row the actual lost old edge set is among
the subsets of E(M) of size at most C+2-m. The loss subset and
padded slack are not required to satisfy a joint budget: that
extra freedom only enlarges the relaxed search.

## Finite projection

Use exact joint canonicalization of (M,t) under the 120 old
relabelings. Separately enumerate the J charts up to all
permutations on their own vertex set. For a connected order-five
chart require a perfect matching after each vertex deletion;
the remaining case directly checks two disjoint triangles.
No equality or inducedness assumption about ambient G[J] is used.

For each row, chart J and allowed lost old-edge subset, assign an
ambient J-contact mask A_x independently to each old x. The cap
d_x+|A_x|<=9 is necessary. For each retained old H-edge xy,
A_x union A_y covers the edge set of J, because each J-edge
is a disjoint H-edge and must have a G-bridge to xy. Insert the
old edges of M, the edges of J and the assigned contacts; reject
any C8 already in that subgraph of G.

For each old x, at least max(0,9-t_x-|A_x|) of its H-neighbors
are outside U union V(J). Keep up to three distinct ones as
petals. Each petal p has an ambient mask B_p into J; since xp
is in H, A_x union B_p must cover J, by the same bridge rule.
The search tries all these masks with repetition, allowing
different petal vertices to have equal masks. It keeps only
edges to x and the selected J-contacts, ignoring additional
ambient edges. Thus rejecting every choice for one old x
contradicts the actual host. Choices for different old vertices
are not assumed disjoint or jointly realized. An early per-old
test applies the same rule to the smaller projection J+x.

The cycle DFS only searches through the most recently inserted
vertex, starting from a previously checked C8-free projection.
It takes seven edges to distinct earlier vertices and checks
the closing edge. No possible earlier cycle can disappear by
an insertion. The input J alone has order at most six.

## Exact replay

From this dossier:

```sh
c++ -std=c++17 -O3 small_cover_boost.cpp -o /tmp/c8-weak
c++ -std=c++17 -O3 five_old_joint_ports.cpp -o /tmp/c8-ports
for C in 0 1 2 3 5 6 7 8 9 10; do
  /tmp/c8-weak 5 9 "$C" -1 all >"/tmp/c8-weak-$C"
  tail -1 "/tmp/c8-weak-$C"
  if [ "$C" -ge 5 ]; then
    /tmp/c8-ports "$C" 5 <"/tmp/c8-weak-$C"
  fi
done
/tmp/c8-ports 6 6 </tmp/c8-weak-6
```

Each ports row reports C, J-order, old edge count, the number
of J charts, joint weak old-row orbits, surviving old-row orbits,
and the surviving row/chart pairs. Both survivor columns are
zero throughout [the replay log](five_old_joint_ports-9.log).
This closes d=2 and hence the sharp bound at degree 9.

The checked Lean modules are listed in [LEAN-STATUS.md](LEAN-STATUS.md).
The matching input, graph reductions and machine census are not
yet replayed in Lean. No priority claim is made here.
