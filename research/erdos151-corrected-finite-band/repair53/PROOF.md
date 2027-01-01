# Completing the K4-free H(n) ≤ 12 band of Erdős #151

**Result.** Every K4-free graph G on 53 vertices has a set avoiding all
inclusion-maximal cliques of size at least two of cardinality at least H(53),
provided H(53)≤12. Combined with the pinned Palomar theorem for n≠53 this
gives τ(G)≤n−H(n) at every n with H(n)≤12. This does not solve Erdős #151
or the unbounded K4-free case. This is a paper proof using the linked
published results; its
new graph arguments have not all been checked in Lean.

## Prior inputs and exact scope

Use SanskarX10 et al., [Palomar proof commit cfa5945](https://github.com/SanskarX10/palomar-erdos151/commit/cfa594502e74cf63066d29481ed39bee917bff99), pinned [71e8ad9](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd).
See [Solution.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Solution.lean)
and [Proofs/Twelve.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean).
The four-anchor star/square dichotomy is credited to
[open-math-agents #19010](https://github.com/lefttosolve2/open-math-agents/pull/19010).
The checked 7-link extension and Seymour inputs, discharged by
[Proofs/BikovAndSeymour.lean](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/BikovAndSeymour.lean),
have no n≠53 limitation. Published numerical inputs used below:
[McKay–Zhang](https://doi.org/10.1002/jgt.3190160111), R(3,8)=28;
[Goedgebeur–Radziszowski](https://arxiv.org/abs/1210.5826), Table 13,
e(3,8,27)=85 and R(3,7)=23 (see their Table 3 and cited original work);
[Jensen–Royle](https://doi.org/10.1002/jgt.3190190111), every K4-free graph
on at most 10 vertices is 4-colorable. 
## Residual lemma

Call an edge of G **lone** if it belongs to no G-triangle. A set is free
iff it contains neither a G-triangle nor both ends of an ambient lone edge.
In particular an open neighborhood in a K4-free graph is free.

Let G be K4-free, Δ(G)≤11. Let F≤G have every nonisolated vertex of
degree at least 8 and every edge of F lie in a triangle of G (in our
application F-codegree is at least 2). Call those nonisolated vertices
active. If R has 27 vertices and at least one active vertex, then R has an
ambient-free set of size 8.

Proof. Suppose no such set exists and let Q=G[R]. The open-neighborhood
observation gives Δ(Q)≤7, hence e(Q)≤94. Write L for the ambient lone
edges whose ends are in R, m=|L|. Bikov's link extension gives a
red/blue edge-coloring of Q with no monochromatic triangle: induct on
vertices; the neighborhood in Q is triangle-free and has at most seven
vertices, and the checked link lemma colors the edges from the restored
vertex. To each color add all edges of L. Each resulting graph is
triangle-free (no lone edge lies in a G-triangle), and each independent
set in it is ambient-free (a G-triangle cannot have all edges of the
opposite color). Thus each is a (3,8;27)-graph and has at least 85 edges.
Their edge counts sum to e(Q)+m, so m≥76.

Let T be the graph on R consisting exactly of edges lying in a triangle
of Q. Since T excludes L, it has at most 94−76=18 edges. T is 4-colorable:
if not take a vertex-minimal induced subgraph with chromatic number
at least 5, necessarily minimum degree at least 4, so it has at most 9
vertices, contrary to the stated Jensen–Royle theorem. Choose a proper
coloring into four classes, perhaps empty. For each of the three perfect
matchings P of the four class labels, put in B_P exactly those T-edges
whose endpoint labels are matched by P. Color B_P blue and every other
Q-edge red. Blue is bipartite within each matched pair and cannot make
a triangle. Every triangle of Q uses three distinct labels and has exactly
one matched edge among them, so cannot be entirely red. Thus each
L∪B_P is again a (3,8;27)-graph. The three B_P partition E(T), so one
has at most floor((94−m)/3) edges. Consequently
85≤m+floor((94−m)/3), or m≥81.

For every (3,8;27)-graph the minimum degree is at least 4: degree at
most 3 leaves at least 23 nonneighbors other than the vertex, supplying
7 independent vertices by R(3,7)=23. At any v in R, set ℓ=deg_L(v).
Because all three L∪B_P have minimum degree at least 4 and the B_P
partition E(T), deg_T(v)≥3(4−ℓ) when ℓ≤4. Since deg_T(v)+ℓ≤7,
this forces ℓ≥3. At each active v, at least 8 incident F edges are
disjoint from the ℓ≥3 lone edges; Δ(G)≤11 then forces ℓ=3, and every
incident nonlone edge of G to belong to F. Thus no T edge crosses the
active/inactive partition of R, and T restricted to the active vertices
has maximum degree 4. If k is their number, 2m≤7(27−k)+3k=189−4k.
As m≥81, k≤6.

Every K4-free graph on at most six vertices of maximum degree at most
four is 3-colorable. For a short proof, assume not and take a vertex-
minimal non-3-colorable induced subgraph F0. Its minimum degree is at
least three. Order at most four contradicts K4-freeness. At order five
the complement has maximum degree at most one: two disjoint complement
edges give a 3-coloring of F0, but at most one gives a K4. At order six
the complement has minimum degree at least one and maximum degree at
most two. Its components are paths or cycles. If all even, their
perfect matchings give a 3-coloring of F0. Otherwise there are two
components of order three. Both cannot be P3 (their endpoints give
a K4 of F0). A C3 gives an independent triple in F0; an edge and the
remaining vertex of the other component complete a 3-coloring.

Since T has no active-to-inactive edges, use only three colors on the
active part and any proper four colors on the inactive part. At any active
v, choose the pairing matching its color with the absent fourth color.
The corresponding L∪B_P has degree three at v, a contradiction. This
proves the residual lemma.

## Exact Palomar star budget

Use the star branch of [Twelve.lean, h12_star_budget_certificate](https://github.com/SanskarX10/palomar-erdos151/blob/71e8ad9a24d8239e4a28acc28155cf387be6a9dd/Proofs/Twelve.lean#L989).
Write N(x)=N_G(x), U(x)=N_F(x). Its choices are center b, G-independent
J⊆U(b), and three distinct leaves L0⊆J. Put A={b}∪L0 and, for x∈L0,
C_x=N(b)∩N(x), d_x=|C_x|, X_x=U(x)∖({b}∪C_x),
Y_x=N(x)∖({b}∪C_x). Let r_x=2,1,0 according as d_x≤4,
5≤d_x≤6, or d_x≥7. The alternate set E_x can be **any** independent
r_x-subset of X_x; the set is nonempty by the Palomar proof
(8≤|X_x|+d_x+1 and X_x is triangle-free).
Write q_x=|Y_x|−r_x. The branch hypothesis is
4+deg_G(b)−|J|+sum_x q_x≤26.

Retain I_b=J and I_x={b}∪E_x at each leaf. The exact deleted set,
including anchors, is
D=A ∪ (N(b)∖J) ∪ ⋃_x(Y_x∖E_x).
Indeed, each leaf's other neighbors are center and C_x, and
C_x⊆N(b)∖J by independence of J. Conversely every displayed
non-anchor deletion is required at its defining anchor. The three kinds
of blocks (A, central block, leaf blocks) are disjoint across kinds,
because Y_x∩N(b)=∅ and b∉Y_x. In particular any intersection between
two leaf blocks makes |D|≤25. Each set I is G-independent, consists
of neighbors on ambient nonlone edges, and contains every neighboring
anchor; hence any ambient-free subset of R=V(G)∖D glues to all four
anchors without creating a maximal clique.

If any choices give |D|≤25, choose 28 remaining vertices and use the
Palomar induced-graph free-set bound H(28)≥8: a free set relative to the
induced graph is also ambient-free, since an ambient lone edge stays
lone and an ambient triangle remains a triangle. Else |D|=26 for
every choice, so every choice makes the leaf deletion blocks pairwise
disjoint. If any resulting R contains an active vertex, the residual
lemma applies and we are done.

Suppose therefore all choices leave no active vertex in R. Then J=L0:
each vertex in J∖L0 is active and outside all deletion blocks. Fix any
E selection, x∈L0, and v∈E_x. It is active and outside N(b) and A, so
some other leaf y currently deletes it. Keep all choices except E_x
fixed. Every alternative E_x must contain v: otherwise both leaves'
deletion blocks contain it, reducing the budget to 25. This argument
for every v∈E_x shows every E_x is the unique possible independent
r_x-set. If r_x=2, then X_x has at least three vertices and can have
at most three: with a unique independent pair, any two outsiders
together with either endpoint form a triangle. Thus |X_x|=3, d_x=4,
giving q_x≤11−1−4−2=4. If r_x=1, then |X_x|=1 and d_x=6,
hence q_x≤3. If r_x=0, then d_x≥7, also q_x≤3. Our budget is
therefore at most 4+11−3+3·4=24, a contradiction. This completes
the star branch.

## Square branch without a unique-cone assumption

Use the pinned cubic branch, where every F-edge has equal G/F codegree
three, every nonisolated F-link is cubic on eight vertices, and the
ambient graph on the F-neighbors agrees with the F-link. Such a link
of independence at most three is the Wagner graph W. To see this,
an eight-vertex cubic graph of girth at least five would have at least
1+3+6=10 vertices by the radius-two ball bound. Thus the triangle-free
link has a square S. There are four edges from S to its complement,
so the four-vertex complement also has four edges and must be a
square. Cross edges form a matching. Up to dihedral relabeling the
matching either identifies the cycles (a cube, of independence four),
or identifies the first cycle with one of the two other Hamiltonian
cycles of K4 (equivalent by a dihedral relabeling). The latter is
Wagner. Its two squares have matching cross edges, and direct
inspection of W=C8 plus the opposite chords gives at most two common
neighbors for any distinct nonadjacent pair.

Take S in the link of p as anchors. At each s retain its two
neighboring square anchors and its match q_s in the other square.
Retained triples are independent in G since G[N_F(p)]=F[N_F(p)],
and all retained edges are in F, hence ambient nonlone. Each q_s
survives every deletion block, being nonadjacent to the other
anchors. Write D_s for the unretained G-neighbor block of s. Two
consecutive anchors' blocks intersect in the three common neighbors
of their F-edge, all erased. If M is the fourfold intersection,
equal codegrees on F-edges imply that each member of M is an
F-neighbor of each anchor. In the Wagner link of any anchor s it
would be a common neighbor of the two square neighbors of s;
these are nonadjacent. Thus |M|≤2. Pointwise along C4, the number of
adjacent pairs within an anchor-incidence set of multiplicity m
is at most m−1 unless it contains all four anchors, in which case
there is one extra. Therefore the union of the four blocks has
size at most their total size minus 12 plus |M|. In particular,
the total deletion including four anchors is ≤ 4+4(Δ(G)−3)−12+2.
A former script that claimed a stronger |M|≤1 used the wrong
cyclic order of the square. The 21-vertex Fano flag graph explicitly
refutes that stronger universal claim; it is neither assumed nor
needed here.

For Δ(G)≤11 this leaves ≥27 vertices at n=53. The q_s are F-active;
select a residual 27 containing one and apply the residual lemma,
then glue the four anchors.

## Branch coverage at n=53

1. If Δ(G)≥12, an open neighborhood is ambient-free of size at least
   H(53) by the H(53)≤12 assumption.
2. If G admits a triangle-monochromatic-free 2-edge-coloring, the pinned
   `free_of_coloring` argument gives a free set of size H(53) at any
   order without further restrictions, adding every ambient lone edge to
   either chosen color. Thus this covers H(53)≤11 as well as equality.
3. Otherwise the non-colorable branch of pinned `oma151_h12_core`
   gives a nonempty edge-minimal F with every active degree ≥8 and
   F-codegree ≥2 on each edge, plus the Seymour triangle count. This
   construction does not assume a value of H(53); the H≥12
   hypothesis of the combined lemma is used only in its *other*, already
   separate colorable branch.
4. The pinned `oma151_h12_star_or_square` splits into exactly existence
   or nonexistence of the star numeric budget described above. Existence
   is now resolved, giving a free set of size 12. Nonexistence implies
   the weight constraints, and then
   `h12_residual_overlap_certificate` →
   `h12_overlap_from_weight_bound` →
   `h12_certificate_of_tight_links` →
   `h12_square_deletion`.
   No n≥54 assumption is used in any of these intermediate deductions.
   The square construction above retains four active vertices while
   retaining the original deletion bound of 26. Hence the new residual
   lemma applies, and no hypothesis n≠53 remains.
5. For n≠53 simply use `Erdos151.cliqueTransversal_partial` as printed
   in pinned Solution.lean, with H(28)≥8 from McKay–Zhang; hence
   H(n)≤12 suffices without exception. By the
   [primary R(3,13)≥61 construction](https://arxiv.org/abs/2603.09172)
   the new band in particular contains every n≤60. It is not asserted
   that H(53)=12, and no claim is made for H(n)≥13.

## Replay and limits

Run `python3 small_active.py` for an independent exhaustive labeled
check of the elementary six-vertex coloring lemma. Expected counts of
K4-free graphs of maximum degree four on respectively 1 through 6 vertices:
1, 2, 8, 63, 958, 25313. This code has no third-party dependencies.
Optional `python3 triangle_deletion.py /path/to/nauty/geng` reproduces
an exact small-search diagnostic, not needed for the proof. The Wagner branch uses only the analytic local link characterization above. `Boundary.lean` isolates arithmetic implications only; no claim
of end-to-end Lean verification.
