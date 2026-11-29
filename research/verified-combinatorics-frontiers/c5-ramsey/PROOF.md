# A sharper diagonal five-cycle Ramsey upper bound (working proof)

All graphs are finite simple, and forbidden paths/cycles need not be induced.
For any C5-free graph G, putting a=alpha(G), we prove:
  e(G) <= 6 a^2;
  e(G) <= (27/5) a^2 + 3a.
The numerical constant 6 is best possible for the all-order homogeneous
inequality, by K4. The second bound is tighter for large a.

Choose a maximum-degree vertex v of a nonempty G, put d=deg(v), let
A=N(v), L2 be the set of vertices at exact distance 2, and B={v}∪L2.
Split B into B0 (v and vertices isolated in G[L2]) and B1 (the rest).
If xy is an edge in L2, then any parent of x and any parent of y in A
must be equal, since otherwise v,a,x,y,b would spell a C5. In particular
each vertex of B1 has a unique parent in A. Thus a connected component
of G[B1] has the same common parent, and no such component contains a
simple four-vertex path (its common parent could close the path).
Similarly G[A] has no simple four-vertex path, since v would close it.

A connected graph with no simple four-vertex path is a star, a triangle,
or an isolated vertex. For a triangle, any connection to an outside
vertex makes a four-vertex path. If triangle-free, no cycle is possible
(any longer cycle contains such a path), so the component is a tree
of diameter at most two. In particular A and B1 are each 3-colorable
and e(G[A])≤d. The same description proves chi(G[A∪B])≤4 directly:
color A with three colors, give B0 a fourth, and give each B1 component
three colors other than its common parent's color. The bound is tight
for K4. For additionally K4-free G both local families are bipartite, so
the same gives three colors; additionally triangle-free G makes both
A and L2 edgeless, and the ball is bipartite.

Let b=alpha(G[B1]). Then |B0|+b≤a (B0 has no edges to B) and |B1|≤3b.
Fix a largest independent set in B1 and a three-coloring of A. Pick
one of its three classes uniformly, then add all the fixed independent
vertices of B1 whose parent is not in that class. This gives an
independent set in G, of mean size (d+2b)/3. Thus 2b≤3a−d, and
  |B| ≤ a+2b ≤ 4a−d.
Also B is itself 3-colorable and v is isolated there, so |B|≤3a−2.

Delete A∪B and write H for what remains. No vertex of A has an edge to H,
so alpha(H) ≤ a−alpha(G[A]) ≤ a−d/3. Every removed edge is incident
to B or lies within A. At most d|B|+d edges are removed. We induct
on vertex count, with empty graph immediate and maximum degree d≤2
handled by greedy independent selection, which gives |V|≤3a and
e≤|V|. For d≥3,
  e(G) ≤ 6(a−d/3)^2+d(4a−d)+d
       = 6 a^2+d−d^2/3 ≤ 6a^2.
For the stronger asymptotic version use:
  d min(3a,4a−d) ≤ (27/5)[a^2−(a−d/3)^2].
Indeed when d≤a the difference between the right side and 3ad
is (3/5)d(a−d); when d≥a the difference against d(4a−d)
is (2/5)d(d−a). The linear induction term difference is 3(d/3)=d,
which pays the extra +d. Base case d≤2 is still sufficient.

# Ramsey corollary
Let N_k=R_k(C5)−1, so a coloring of K_n with no monochromatic C5 has
n≤N_k. In color i the independence number is at most N_(k−1), since any
independent subset uses the other k−1 colors. Summing edge bounds,
  n(n−1) ≤ 2k[(27/5)N_(k−1)^2+3N_(k−1)].
In particular N_k ≤ sqrt((54/5)k) N_(k−1) + O(sqrt k), with an absolute
constant (use n−1≤sqrt(n(n−1)) and
sqrt((27/5)x^2+3x)≤sqrt(27/5)x+3/(2sqrt(27/5))).
Divide by P_k=sqrt((54/5)^k k!). The additive normalized increments
O(sqrt k/P_k) sum, so R_k(C5)=O(sqrt((54/5)^k k!)).
The simpler uniform 6-edge bound gives O(sqrt(12^k k!)).
Compare to Li's recorded sqrt(18^k k!) scale (temporary priority check)
and the general Axenovich et al. arXiv:2510.17981 bound. Neither
this nor the bounds in those papers settle the C5/C3 ratio from #554.
Written proof pending full mathematical and Lean review.
