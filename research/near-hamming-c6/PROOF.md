# Exact simple C6 from one-shore near prototypes

Input is ordinary adjacency lists of a simple undirected bipartite graph
(choose a shore or try both), with n total vertices, m edges, and adjacency
rectangle B. Suppose its row neighborhoods have a Hamming radius-r cover by
k binary prototypes, not necessarily input rows. No cover, rank
decomposition, or vertex order is needed. The result counts unoriented,
noninduced, *simple* six-cycles, including in dense bicliques.

Use exact deterministic persistent segment-tree interning, keyed by depth
and children, for the row sets. Build all roots in soft O(m+n), and descend
only at unequal nodes to find at most 2r+1 differences between two rows in
soft O(r+1). Greedily keep a new input row as prototype when it is farther
than 2r from all earlier prototypes. Each ball of radius r yields at most
one chosen prototype (triangle inequality), so this takes soft O(nk(r+1))
and returns a signed error matrix E=B−UV^T, where U is the one-hot
assignment to selected rows and V has the selected row vectors as columns.
The discrepancy list of each row has at most 2r entries. The algorithm for
a supplied radius does not need to be told k. This step is the
already-established #173 cover recovery, not a new rank recovery claim.

Let d be the row-degree vector, K=B^T B, K0 be K with diagonal zero, and
K_w=B^T diag(d−2) B. Then
  6 C6 = tr(K0^3) − 3 <K0,K_w> + 2 sum_i d_i(d_i−1)(d_i−2).
Indeed choose three distinct ordered column vertices. The unconstrained
product picks one row center for each consecutive pair. If the two centers
incident to a common column coincide, choose their common row i and the
other center shared by the two remaining columns. There are d_i−2 choices
for the intervening column; this coincidence term is <K0,K_w>. Any
intersection of two distinct coincidence events forces all centers equal,
giving the last term by inclusion–exclusion. Each simple cycle has six
orderings of its column vertices and then fixes all centers. Thus repeated
walks are not counted.

For diagonal weights D splitting B gives
  B^T D B = E^T D E + F_D M_D F_D^T,
  F_D=[V,E^T D U], M_D=[[U^T D U,I],[I,0]].
For D=I write F,M and H=E^T E−diag(K), so K0=H+F M F^T.
For D=diag(d−2) write G,N and J=E^T D E. Put P=F^T F, R=F^T H F,
and Z=F^T G. Cyclicity of trace gives
  tr(K0³)=tr(H³)+3 tr(M(HF)^T(HF))+3 tr(MPMR)+tr((PM)^3)
and
  <K0,K_w>=<H,J>+tr(M F^T J F)+tr(N G^T H G)+tr(M Z N Z^T).
These formulas are valid with zero entries, signs and arbitrary row
degrees. No loop is submitted to a triangle routine. The diagonal
terms of tr(H³) are sum_i H_ii³ + 3 sum_{i!=j} H_ii H_ij²; the
rest is six times the weighted undirected triangle sum of its off-diagonal
support.

Let L=sum_i |supp E_i|² and S be the number of distinct unordered
off-diagonal pairs appearing in some E row (before any cancellation).
Compute H,J by enumerating and sorting signed products in soft O(L+n).
Build F,G by one pass over errors plus O(nk), since U is one-hot.
Sparse times skinny costs O((S+n)k). Dense skinny Grams cost
soft O(nk^(w−1)) by O(n/k) square blocks of side O(k); all little
matrix products cost O(k^w), absorbed. Weighted triangles on S edges
cost soft O(S^(2w/(w+1))): process first low-degree vertex of each
triangle, threshold T, in O(ST) by enumerating its incident pairs
with deterministic adjacency probes; all-high vertex count ≤2S/T,
evaluate trace cube of the signed matrix, and balance. For rigorous
unconditional bit bounds one may choose w=log_2 7 (Strassen), so a
fixed-depth-per-doubling integer recursion keeps intermediates
polynomial in n, all arithmetic O(log n) bits. The same formula with any
fixed exact rational bilinear square multiplication scheme exponent w
holds by rescaling each recursion level by a constant common
denominator (only O(log n) levels); square bounds stated solely over a
field of unsuitable characteristic do not automatically apply.

Total deterministic bit time, suppressing logs:
  m+n+nk(r+1)+L+Sk+nk^(w−1)+(S+1)^(2w/(w+1)).
Here L≤4nr² and S≤L/2. On one prototype with at most two actual
errors per row this is soft O(m+n^(2w/(w+1))) even if the actual
maximum degree and full rational rank grow polynomially. Radius
dovetail from dyadic guesses is optional when no useful bound is given;
a fixed r, including r=2 in the example, already needs no certificate.

## Matched regime and comparisons

Take N=2^s left rows, N private columns and t=floor(N^0.49) core
columns. Every row meets its private column and every core column
except its cyclic label modulo t. For large N this is connected and
twin-free; distinct core columns exclude disjoint nonempty fibers, and
private columns have degree 1. It is within radius two of the single
all-core prototype. The identity private submatrix has full rank N.
In the explicit original input order left rows, private columns,
core columns, the dyadic split of the first 2N vertices exposes
rank N, even if the full input tree is padded to a power of two.
There is a K_{floor(N/2),floor(t/2)} subgraph using half the
core columns and rows with labels outside that half, so degeneracy is
Theta(t), not fixed. The new bound is soft O(m) on *every* radius-two
one-prototype input with m>=N^1.49, since Strassen gives triangle
exponent <1.48. The old published generic bounded-degeneracy
C6 theorem (ICALP 2025 Theorem 1.2,
https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.124)
has f(degeneracy) times m^d3 in its near-linear-size formulation and
is not input-linear here by its bound; do not read constant-degeneracy
m^1.41 as a uniform bound at growing degeneracy. The older
Alon–Yuster–Zwick exact aggregate O(n^w) count
(https://theory.stanford.edu/~virgi/cs267/papers/cycles-ayz.pdf)
also does not supply the stated input-linear guarantee.
Materializing literal wedges on the cheaper shore of this test family
costs Theta(N t²), versus input size Theta(Nt). A dense full Gram
also costs quadratic just to materialize when taken on the row shore.
These are differences in algorithmic guarantees, not lower bounds or
an unrestricted record; a specialized formula for this single family
is also easy. The contribution is the no-given-cover guarantee for
all graphs satisfying the parameters, not a new inclusion–exclusion
identity or fast weighted triangle primitive.

## A limitation, not a lower bound

For any simple graph X with M edges and no isolated vertices, take
one row for each edge, all t universal core columns in every row,
and two additional column incidences per row for the endpoints of its
edge. Then the *unmodified* C6 output minus these three elementary
terms is exactly #triangles(X):
  binom(t,3) M(M−1)(M−2),
  binom(t,2) sum_v d_v(d_v−1)(M−2),
  t sum_{uv in E(X)} (d_u−1)(d_v−1).
These count column triples with 3,2,1 core columns, respectively.
With three private columns, the row for each edge is unique, so
only triangles contribute. For t=1 or other fixed positive t this is a
linear-size triangle-to-C6 reduction with one prototype and radius two;
an unconditional input-linear algorithm for the entire radius-two
class would already give input-linear sparse triangles. This is not
a hardness assumption about the dense regime above.
