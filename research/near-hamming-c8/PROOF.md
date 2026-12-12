# True C8 counts from one-shore near prototypes

Take a simple undirected bipartite graph given by its ordinary lists, with n
vertices and m edges. On one shore, suppose all row sets lie within Hamming
radius r of k binary prototypes, which need not be given or be input rows.
The desired count is of unoriented simple noninduced C8 subgraphs.

Use the same exact Hamming-cover recovery as the prior C4/C6 interfaces:
intern persistent binary trees for all row sets, and compare unequal
subtrees only, stopping at the (2r+1)-st difference. A greedy cover with
radius 2r and input-row prototypes has at most k classes, since no two
chosen rows belong to one radius-r ball. The input/certificate recovery
cost is soft O(m+n+nk(r+1)), including extraction of the signed row lists
E_i=B_i−C_type(i) and dense prototypes in O(nk). The rest works for any
certified support sizes r_i=|E_i|≤2r, including r_i≥3. Define
L_j=sum_i (1+r_i)^j for j in {2,3,4}.

## Exact algebra: separate collisions on each shore
Label the four row positions i=0..3 and the four column positions j=0..3;
row i meets columns i,i+1 modulo 4. The ordinary graph cycles equal the
injective embeddings of this fixed shore-preserving labeled pattern
divided by 8 (four possible starts on the chosen column shore, two
directions). Enforce distinctness of row labels and column labels
separately by Möbius inversion on the two 15-element partition lattices.
A partition pi multiplies the identified hom count by
product over blocks A of pi of (-1)^(|A|−1)(|A|−1)!.
Assignments coinciding across shores are impossible. Parallel identified
edges are collapsed *before expansion*, because B is zero/one; powers
of signed E cannot be dropped.

For each partition pair, and each type assignment to the row blocks
(at most k^4), expand each distinct incident edge B_ij=C_(type(i),j)+E_ij.
The prototype choices affect only unary gates on the column labels.
Sum each row block independently. If it retained s residual choices,
the resulting table on its s distinct column *variables* is
  F(x_1,...,x_s)=sum over row i of this type of E_i,x_1 ... E_i,x_s.
The host coordinates of the variables may coincide; enumerate ordered
tuples WITH replacement through the residual lists. Scalar factors
(s=0) are class sizes. For s>0, sort/sum emissions at cost soft O(L_s)
(with L_1≤L_2); deleting aggregate zeros is safe. Unary gates from
different factors, and all unary residual factors, are multiplied
pointwise. All signs and integer multiplicities are preserved.

## Complete reduced-query evaluation
There are ≤4 column variables. Call factors of arity at least 3 large.
An unmerged original row has only two incident edges, so a large factor
consumes a row partition block containing at least two original rows.

* With two large factors there are exactly two row blocks and thus no
  other non-unary factor. Apply all relevant unaries once, group both
  factors by their common coordinates, then multiply their matching
  sums. Unused variables produce sums of their unary. This is linear
  in sparse table sizes up to logs.
* With exactly one large factor of arity 4, all variables are in it.
  Probe the remaining ≤2 binary tables on each tuple and sum.
* With exactly one large factor of arity 3, there may be only one
  outside variable. Multiply into the large factor all binaries
  contained in its scope. A single outside spoke is summed into a
  unary on its inside endpoint. Two outside spokes with the same
  inside endpoint are pointwise multiplied first. If two spokes
  connect distinct inside variables to the outside variable, fold
  in the unary on the third inside variable and sum it out, turning
  the large factor into a requested binary table. Count a weighted
  typed triangle over the two inside endpoints and the outside
  variable. The support bound for this triangle is O(L_3), not L_4.
* With no large factor, pointwise merge duplicate binary scopes
  with their weights; then treat isolated coordinates and peel
  leaves by weighted group-sums. A simple graph with ≤4 edges
  on ≤4 variables has no nonempty 2-core other than a triangle
  or C4. For the latter, exactly four distinct binary factors
  remain; hence all four row positions remained distinct, all
  column positions were distinct, and every original edge is
  residual. For fixed types, the four sparse binary factors
  can be different symmetric signed matrices. Count them as
  a typed 4-cycle on disjoint copies of the column domain; a
  host coordinate repeated on two different role copies is
  permitted at this stage, as required by homomorphism semantics.
  The original partition sum, not typed role disjointness,
  enforces injectivity. Both binary cyclic kernels have O(L_2)
  support. The only arity-3 route was already covered above.

For signed weighted typed C4 use the ordinary undirected weighted C4
counter on the four-part domain and extract the colorful count by
inclusion-exclusion over omitting parts (a true colorful C4 makes the
four required factors in cyclic order exactly once). There is a
deterministic elementary soft O(S^1.5) algorithm for weighted C4:
order vertices by (degree,index). For each v, sweep two-edge paths
v-x-u with x,u < v. Group by u≠v; append the products w(vx)w(xu)
and update the answer by the product times the preceding group sum.
Each C4 is counted at its greatest vertex by its unique opposite
vertex and unordered pair of middle vertices. Cost is bounded by
sum_edges min(deg(v),deg(x))=O(S^1.5); for example split at sqrt(S),
charging light endpoints ≤sqrt(S) per edge and using at most
2sqrt(S) high neighbors per high endpoint. Signed products and
triangular cancellation pose no problem. Triangle counting has the
same conservative bound by the standard degree-oriented wedge scan.

## Complexity and comparisons
An unconditional bit bound, for fixed cycle length and polynomial-size
integers, is
  soft O(m+n+nk(r+1)+k^4[L_4+(L_3+1)^1.5+(L_2+1)^1.5]).
Here the O(1) partition and expansion costs are explicit constants and
the conservative exponent has an elementary algorithm. On k=1,r=2
and m=Omega(n^1.5), this is input-linear up to logs. The same promise
includes growing degeneracy and full supplied-order rational dyadic
width: take N power of two rows, N private columns and floor(sqrt(N))
core columns; row i meets its unique private column and every core
column except i mod the core size. This is connected and twin-free
for large N and has a biclique of growing min-degree among about half
the rows and core columns. Given order rows, private columns, core
columns, a dyadic split (even after padding) exposes the identity
crossing of rank N. Literal weighted Gram expansion on the denser
shore costs Omega(N^2); full wedges on either shore cost Omega(N^2).
The general ICALP 2025 exact C8 result Theorem 1.2 is
f(degeneracy) soft O(n^d4), d4<1.48, not input-linear for this promise.
Reference: https://doi.org/10.4230/LIPIcs.ICALP.2025.124

Additional arithmetic bound: replace the triangle and C4 exponents with
the published weighted typed routines, respectively <1.41 and <1.48
in the exponents of that paper (Lemma 6.1 / Sections 1.2.1 and 6).
The weighted algorithms only use sums/products, support and degree
thresholds, not numerical positivity; sign handling can alternatively
be done by partitioning each of the 3 or 4 required edge types by sign
and inserting the resulting fixed product sign. In that arithmetic
model m=Omega(n^1.49) suffices for one prototype and constant radius.
An exact growing bit bound with those same exponents additionally
uses a fixed near-exponent rational bilinear multiplication scheme
and logarithmic bit growth under recursion (clear a constant common
denominator per level), i.e. any fixed positive exponent slack supported
by the scheme. This does not assume that a unit-cost field oracle or
a small-field arithmetic bound automatically provides an exact bit
algorithm. The 1.5 result requires no such convention. No general
best or literature priority claim is made.

## Linear-size converse and limitation
For a bipartite simple X, create one row per edge whose neighborhood is
its two endpoints plus a universal column c. This is a radius-two
one-prototype instance even for arbitrary X. C8s avoiding c correspond
bijectively to C4s of X, by suppressing edge rows. For C8s through c
there are three private columns a,b,d in order, up to reversal.
The two middle row centers must be precisely edges ab and bd of X.
Since a,d lie on the same shore of X they are not adjacent. Their
remaining incident edge lists are therefore disjoint and exclude
both fixed centers; the number of choices is
(deg(a)−1)(deg(d)−1). Sum this over each b and unordered neighbors a,d,
in linear time using the square of the sum minus the sum of squares.
Subtract from the C8 count. To reduce arbitrary simple X, first take its
bipartite double cover: any projected C4 is injective because opposite
same-shore copies are distinct, while every two opposite-shore
positions are adjacent and the base has no loops. Every original C4
lifts exactly twice. This is an unconditional linear reduction, not a
claim of a matching lower bound.

## Stronger input-linear regime: a sparse residual-pair graph
Let R have one edge for each distinct pair co-occurring in some error
row (whether or not its weight cancels), S=|E(R)|. Every binary table's
off-diagonal support is contained in R, including a projection of any
large factor: the two surviving distinct coordinate values still occurred
in one error row. Pointwise parallel-factor collapse and unary filters
can only remove edges. Thus the typed triangle and C4 support has degree
at a copy of v bounded by a constant times (1+deg_R(v)); each underlying
edge appears only constantly many times, and the extra edges involving
the same v in two different role copies contribute O(n+S) to the
min-degree sum. The same degree-oriented sweep therefore charges
O(n+S+sum_{xy in R} min(deg_R(x),deg_R(y))) to either cyclic kernel.
This can replace both power terms in the unconditional bound. If R
has degeneracy d, orient R with outdegree ≤d, so the sum is ≤2Sd.

For a single fixed-radius center, this is a raw-input near-linear
theorem whenever the residual-pair graph at a true, unsupplied center
has bounded degeneracy. Indeed use any first input row as prototype;
the symmetric difference D to the true center has ≤r coordinates.
Each recovered residual row is supported within its old residual
set union D, so its pair graph is a subgraph of R plus edges with
at least one endpoint in D. Placing D first in a vertex addition
ordering of degeneracy d raises the bound by at most r (or place it
last in a removal ordering). There is no need to recognize the promise.
In the displayed twin-free example one may now use floor(N^a) core
columns for *any fixed* 0<a<1, rather than sqrt(N). At the true center
the pair graph consists only of disjoint stars, one for each omitted
core label and its private columns. New reconstruction increases
degeneracy by at most two. E.g. a=1/4 gives soft O(m) on size
Theta(N^1.25) even while supplied-order cut rank is N and host
degeneracy Theta(N^1/4). This is an upper-bound separation from
the cited general algorithms, not an assertion that the specific
displayed fixture lacks an even simpler formula.
