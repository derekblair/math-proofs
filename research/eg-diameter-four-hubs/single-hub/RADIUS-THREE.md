# One cubic-exception hub cannot have radius at most three without C4/C8

Let G be a finite connected simple graph in which every vertex except h has degree three and h has at least one neighbor. Suppose all vertices are within distance three of h. There is a simple C4 or C8. This proof does not assume a bound on the ambient diameter, the positive degree of h, or triangle-freeness.

Assume there is no C4 or C8. Write P,Q,R for the distance-1, -2, -3 layers about h. Every q∈Q has a unique neighbor in P: two give a C4 through h. Call this unique neighbor its label λ(q). Each label occurs on at most two Q vertices because all ports are cubic and adjacent to h. The graph G[P] has maximum degree one because two edges with common middle in P close a C4 through h. In K=G[Q∪R], every Q vertex has degree two, and every R vertex has degree three and at least one Q neighbor. The crucial rule is:

> Any simple four-edge path in K joining two Q vertices has equal endpoint labels. Otherwise close these four edges with the two Q-to-port edges and the two port-to-h edges, all distinct, to obtain a simple C8.

We repeatedly use that two distinct R vertices cannot share two distinct Q neighbors, since these four vertices would form C4.

## The R graph is a matching plus isolated vertices

Every R vertex has at least one Q parent, so G[R] has maximum degree two. Suppose an R component is a path with at least two edges; let r0,r1,r2 be its first three vertices. Its end r0 has two Q neighbors. Choose a Q neighbor q2 of r2; neither Q neighbor q0 of r0 can equal q2, since a common Q neighbor together with r0–r1–r2 makes C4. Applying the four-edge rule to q0–r0–r1–r2–q2 for both choices q0 forces three distinct Q vertices to have the same label, impossible.

If an R component is a simple cycle of length L, each r_i has just one Q neighbor q_i. Again q_i≠q_(i+2) by no C4 and the four-edge rule gives λ(q_i)=λ(q_(i+2)). For each label, the at most two eligible Q vertices can together attach to at most four R vertices. Hence each step-two index orbit has length L/gcd(L,2)≤4. Excluding C4 and C8 leaves L=3 or6. Each step-two orbit then has length three, and its three q_i are pairwise distinct by their neighboring step-two inequalities. This exceeds the two available Q vertices per label. Thus R is a matching plus isolated vertices. Call the vertices incident to this matching paired.

## A paired R vertex cannot have a Q–Q continuation

Suppose r and r' are matched R vertices and that q1 adjacent to r has a Q neighbor q2. In K the two neighbors of q1 are exactly r and q2, so neither of the two Q neighbors g1,g2 of r' equals q1. If one equals q2, the four vertices r,r',q2,q1 give a C4. Otherwise for each g_i the simple path g_i–r'–r–q1–q2 gives λ(g_i)=λ(q2), again three distinct Q vertices with the same label. This is impossible. Thus every Q neighbor of a paired R vertex has its other K-neighbor in R.

## Dual Q graph J

Call q∈Q dual if both of its K neighbors lie in R. Let J have vertex set R and one edge for each such q joining its two R neighbors. This is a simple graph: there are no self-loops in G and parallel dual Q would make C4. If q joins r and s, both r and s have at least two Q neighbors. Their other Q-neighbor sets are disjoint (they cannot share a second Q or give C4). Each choice q_r≠q at r and q_s≠q at s gives a simple length-four path q_r–r–q–s–q_s, hence all choices have the same label. If either endpoint were unpaired, it would have three Q neighbors and its other two Q vertices together with the other endpoint's Q choice would exceed the label capacity. Thus J connects only paired R vertices.

There is no simple cycle in J. A J cycle of length m uses m distinct dual Q vertices in order, one per edge. Two separated by one intervening edge are endpoints of a simple four-edge path along the successive dual incidences in the original graph. Thus their labels are periodic by step two. Each label can occur at most twice. If m is odd this demands m≤2, and if even it demands m≤4. The only potential cycle is length 4, whose expansion along dual Q incidences gives C8. Thus J is acyclic.

By the no-Q-continuation lemma each paired R vertex has two dual Q neighbors, hence J degree two. Every nonisolated vertex of J is paired, and a finite nonempty graph in which all nonisolated vertices have degree two contains a cycle. Hence there are no paired R and no dual Q.

## No isolated R either

Suppose r∈R remains. Its three neighbors q1,q2,q3 are Q vertices, and each q_i has a unique Q mate w_i as its other K neighbor, since there are no dual Q. The mates are pairwise distinct; a shared mate for two would give C4 through r.

If none of the mates belongs to {q1,q2,q3}, each path w_i–q_i–r–q_j–w_j for distinct i,j is simple and forces the labels of all three mates to coincide, impossible. Otherwise there is exactly one internal pair, say q1–q2, with q3's mate w outside. The paths q1–q2–r–q3–w and q2–q1–r–q3–w force all of q1,q2,w to share a label, impossible. Thus R is empty.

## Finish once R is empty

Now every Q vertex has degree two within Q, so Q is a disjoint union of cycles. It is nonempty: otherwise the cubic ports in P would need degree two within P, which is a matching. On any Q cycle of length L≥5, the four-edge rule makes labels periodic by step four. Each label can occur at most twice, so L/gcd(L,4)≤2. The only such L≥5 is eight, already forbidden. Length four is forbidden as well. Thus every Q cycle is a triangle, with three distinct labels (two equally labeled vertices and the third triangle vertex form a C4 through their common port).

If some port p is unmatched in P, it has two Q children, lying in distinct Q triangles because the labels in a triangle are distinct. From each triangle choose one neighboring child of a different port, so that the two new port labels are distinct (each gives two choices). This produces a simple length-six path between the two outer ports, going through p and the four chosen Q vertices. Adding their two edges to h closes C8. Thus P is perfectly matched, with one Q child per port.

A matching edge cannot connect two ports of the same Q triangle, since their children are adjacent, yielding C4. In a Q triangle take two port labels and the four-edge path between them traversing all three triangle vertices. Extend both ends by their respective matching edges to distinct ports outside the triangle's labels. This gives a simple six-edge path between distinct ports, whose two edges to h close C8. Final contradiction.

This is an elementary written proof; it is not a full Lean formalization. Combined with the eccentricity-four packet, it resolves the entire single noncubic hub case in diameter at most four. No claim is made for more than one exceptional vertex or for the unrestricted Erdős–Gyárfás conjecture.
