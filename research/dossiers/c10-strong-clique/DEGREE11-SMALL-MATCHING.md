# At most 63 strong edges at cap 11 and matching number at most six

Let H be the selected strong-clique subgraph of a finite simple graph G
of maximum degree at most 11. Suppose G has no ordinary cycle of length
ten. Write k for the matching number of H. This is a paper proof for
k ≤ 6. It has not been formalized in Lean.

Take a Tutte–Berge set U in H and write u = |U|. The components C of
H − U, indexed by j_C = floor(|C|/2), satisfy
k = u + sum_C j_C. At most 11u selected edges touch U. For each
component the trivial edge bound is f(j_C) = j_C(2j_C+1).
In particular, when k ≤ 5, all components give at most 11j_C and
the total is at most 55.

## If some component is nontrivial

Suppose k = 6 and d = sum_C j_C > 0. If d is 1, 2, 3, or 4,
superadditivity of f bounds the total by 11(6−d)+f(d), respectively
58, 54, 54, and 58. If d is 5 or 6 and two indices are positive,
the sum of f is at most f(d−1)+f(1): transferring one unit from the
smaller index to the larger does not decrease the sum. This gives
total at most 50 for d=5 and 58 for d=6.

If d is 5 or 6 and only one index is positive, its component has
10 to 13 vertices. A 10-vertex graph without a 10-cycle fails
[Ore's condition](https://doi.org/10.2307/2308928). Delete a nonedge's
two endpoints of degree sum at most nine. There were at most
binom(8,2)+9 = 37 edges. For order n from 11 through 13, minimum
degree at least n/2 implies Hamiltonicity by
[Dirac](https://doi.org/10.1112/plms/s3-2.1.69) and at least n²/4
edges. [Bondy's theorem](https://www.sciencedirect.com/science/article/pii/0095895671900165)
then gives pancyclicity or the balanced complete bipartite graph,
both containing a 10-cycle. So a vertex of degree at most
floor((n−1)/2) can be removed. Repeating this argument gives
at most 42, 47, and 53 edges at orders 11, 12, and 13.
Consequently a single positive index gives a total at most 53
in either case.

## If U is a six-vertex cover of H

Now I = V(G) − U is H-independent. Let m count G-edges within U
and let b count those edges not selected in H. For x in U set
r_x = 11 − deg_{G[U]}(x) − |N_H(x) ∩ I|, which is nonnegative.
Counting spokes and then selected edges inside U gives
|E(H)| = 66 − m − b − sum_x r_x. If |E(H)| ≥ 64, the last
three nonnegative terms sum to at most two. In particular
G[U] has at most two edges and every x in U has at least nine
selected neighbors in I (its internal degree is at most m).

For a nonadjacent pair x,y in U, put N_x = N_H(x) ∩ I and
A_x = N_G(x) ∩ I, and use the corresponding notation at y.
Strong adjacency makes N_x − A_y completely adjacent in G
to N_y − A_x: none of the three other possible bridges between
the two disjoint selected spokes is present. If each set has
four vertices, take distinct a_i from the first set and b_i from
the second. The sequence
x,a1,b1,y,b2,a2,b3,a3,b4,a4,x
is an ordinary 10-cycle, a contradiction. Thus at least one
exclusive set has size at most three and |A_x ∩ A_y| ≥ 6.

On any five vertices of U, the complement of G[U] is a complete
graph with at most two edges deleted. For any nonadjacent pair
in this complement their degree sum is at least 8−2−1=5,
so Ore supplies a 5-cycle of G-nonedges. Replace each of those
five pairs by a two-edge path through a different common
neighbor in I, chosen greedily from at least six choices. This
gives a 10-cycle of G, contradicting the hypothesis. The alleged
64 selected edges cannot occur.
