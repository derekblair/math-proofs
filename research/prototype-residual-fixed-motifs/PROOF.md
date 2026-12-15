# Exact fixed bipartite motif counts near neighborhood prototypes

**Theorem.** Fix a finite simple bipartite motif P and constants k≥1,
r≥0, w≥0. The host B is a simple bipartite graph on n vertices given
by ordinary adjacency lists with m edges and its shore labels. Promise that on one shore
there are at most k binary prototypes such that each row differs from
one prototype on ≤r coordinates. Take each row's designated true
prototype as part of the existential witness. Form the true residual
pair graph on the opposite shore, putting an edge between distinct
coordinates occurring together in the symmetric difference of at
least one row with its designated prototype. If this pair graph has
treewidth ≤w, then the number of simple copies of P, or of induced
copies, can be counted deterministically in Õ(n+m) bit operations.
Neither the prototypes, the witness assignment, the pair graph, nor
a tree decomposition is supplied. Constants depend on k,r,w,P.
The promise can be on either shore: try both and reject a trial if
it exceeds the prototype or recovered treewidth cap below. A trial
meeting those caps computes the correct answer whether or not the
original witness exists.

## Recovering a bounded-treewidth signed residual

Regard B as a zero/one L×R matrix. The known exact persistent binary
set-tree method builds all row roots in soft O(n+m). Recursively
reusing equal IDs and stopping after 2r+1 distinct leaves tests two
row sets and extracts differences in soft O(r+1). IDs use deterministic
interning by height and pair of immutable child IDs, never fingerprints.

Greedily designate an input row as a new recovered prototype only if
no earlier prototype lies within distance 2r. Assign each row to the
first covering prototype. At most one chosen row can come from each
true prototype's radius-r ball, so there are at most k; recover all
signed mismatch lists E=B−C_type(·) in Õ(n+m+nk(r+1)). Denote their
actual pair graph R'. We next bound treewidth without finding the true
prototypes.

In the analysis only, a confusion edge joins two true prototype
indices t,u if a row assigned truly to t was assigned by the greedy
rule to a recovered representative truly of type u. The distance
between C_t and C_u is at most r+2r+r=4r. Across all these confusion
edges, the union of differing coordinate positions is already covered
by the union over a spanning forest of the confusion graph: any bit
differing at the endpoints changes on some tree edge of the forest
path. Let D be this union plus the true mismatch coordinates of the
≤k chosen input rows. Thus |D|≤4r(k−1)+kr. For every row, the recovered
mismatch set is contained in its true mismatch set union D, by
telescoping the three symmetric differences. Consequently every edge
of R' is either an edge of the true pair graph or incident with D.
Adding D to every original bag gives width ≤w+|D|.

Now view E as a signed simple bipartite graph, with nonzero edge
weights ±1. Each left vertex has a neighbor set which is a clique
in R'. In a rooted tree decomposition the bags containing a fixed
vertex form a subtree, and each such subtree has a unique closest
node to the root. In a pairwise-intersecting collection of such
subtrees, the deepest of those closest nodes belongs to all the
subtrees: compare it with an intersection node on the common path
from the root, and use connectedness. So every clique lies in a bag.
Attach one new bag containing each left vertex and all its neighbors
to such a bag (arbitrary bag for empty support). Thus E has treewidth
at most max(w+4r(k−1)+kr,2r). If R is empty, separate singleton bags
for the left side also suffice. This is solely an existence argument:
run the fixed-width tree-decomposition algorithm directly on the
explicit O(n)-size graph E. No support-to-bag search or original dense
host decomposition is needed.

Primary algorithm for fixed width: Hans L. Bodlaender, SIAM J. Comput.
25(6), 1305–1317 (1996), https://doi.org/10.1137/S0097539793251219.
A fixed-width nice decomposition with empty root and leaves and O(n)
nodes follows by binary branching and introduce/forget chains of
constant length across each old edge.

## Exact simple copies, without a repeated-walk correction

First fix a placement of the motif shores into L and R. Give the roles
on L recovered prototype types in at most k^|P| ways. For each motif
edge between roles i,j, expand
  B(f(i),f(j)) = C_type(i)(f(j)) + E(f(i),f(j)).
To count induced embeddings, for each additional cross-shore motif
nonedge also expand
  1−B(f(i),f(j)) = (1−C_type(i)(f(j))) − E(f(i),f(j)).
There are only constantly many assignments and expansion masks. Each
term is a sum over injective labeled placements of all roles, with
Boolean unary restrictions (shore, left type, right prototype flag)
and a set of required residual edges weighted by E. Extensions beyond
the residual graph become unary conditions, even for jointly adjacent
background edges. Multiply each term by the global sign contributed
by residual choices on nonedges. Expansion is before summation over
any maps, and injectivity is enforced in the following DP, not
approximated by a trace or inferred from typed copies. Empty,
disconnected and isolated roles are included.

For each nice decomposition bag, store a partial injective labeling of
bag vertices by pattern roles (unused host vertices receive no label),
and a set F of roles assigned to vertices forgotten below the bag.
F is disjoint from the bag labels. For a state sum products of the
weights on required residual edges having at least one endpoint
forgotten, and require those edges to have been checked. An endpoint
not on the boundary or forgotten is outside this partial embedding.
A partial embedding with such an endpoint adjacent in the residual
pattern to a forgotten role is inadmissible.

* Empty leaf has weight 1 in the empty state.
* Introduce a vertex: leave it unused or give it a free role satisfying
  its unary restrictions. No weights yet. If a required neighbor of
  the new role were forgotten, the child state's admissibility would
  have forbidden that child state.
* Forget an unused vertex: delete its boundary position.
* Forget v bearing role p: for every required residual neighbor q of
  p, require q either in F or on the current boundary. For q in F,
  the edge was already checked when the earlier endpoint disappeared.
  If q is on the boundary, multiply by the edge weight E(v,image(q)),
  zero if missing. Then put p in F and remove the boundary position.
  Sum contributions to identical states.
* Join: use identical bag placements and disjoint forgotten sets,
  add products at their union. In a tree decomposition the interiors
  of the two children are disjoint and have no edge between them.
  Admissibility already excludes required edges between these private
  role sets: each child would have rejected the missing neighbor at
  its forget step. Edge weights for boundary-only edges are postponed,
  so no factor is multiplied twice at a join.

The connected occurrences of a vertex make its exit towards the empty
root unique, even if introduced in multiple branches. If a required
edge is present, its two endpoint subtrees intersect, so at the first
endpoint's *highest* forget the other endpoint is on its boundary.
This proves valid full placements all survive. The transition checks
conversely ensure no missing edge survives, and every required edge
has exactly one checked weight. Empty root requires F to be all roles.
There are constantly many states and join pairings per bag, for fixed
parameters. Signed partial sums have O(log n) bits: each is a sum of
up to (n+1)^|P| products of signs under one constant-size term, and
transition additions/multiplications also have logarithmic bit size.

If P comes without designated shores, sum over all its proper
two-colorings into labeled host shores, including both choices per
isolated vertex. Each embedding determines exactly one such coloring.
Divide the total number of injective labeled embeddings by |Aut(P)|
for ordinary unlabeled subgraph counts (also for induced counts).
Thus the conclusion applies to every fixed simple even cycle, and
does not silently treat copies of different chord patterns as induced.
For reference, the generic injective/unlabeled relationship appears
in Curticapean–Dell–Marx, STOC 2017,
https://doi.org/10.1145/3055399.3055502.

## Scope and matched input examples

A general prior alternative is the MSO enumeration framework of
Courcelle–Makowsky–Rotics, Discrete Applied Mathematics 108 (2001),
23–52, https://doi.org/10.1016/S0166-218X(00)00221-3. Indeed, once the
colored recovered residual structure has been built, the original edge
predicate is a fixed Boolean combination of its signed edge relations
and unary prototype flags. A fixed motif embedding predicate can
therefore already be handled by general enumeration on the recovered
bounded-treewidth structure. The proof above supplies a direct small
state algorithm and a raw-input recovery guarantee; it does not claim
new general counting logic or novelty of host-width DP.


Let N be a large power of two. Take N rows, N private columns and
t=floor(N^a) core columns (fixed 0<a<1); row i meets its private
column and every core column except its cyclic label modulo t.
The unknown all-core prototype has radius two; its residual pair
graph is a disjoint union of stars, width 1. The raw graph is
connected and twin-free, m=Theta(N^(1+a)), and contains a biclique
with Theta(N) rows and Theta(t) columns, so ordinary host treewidth
and degeneracy grow at least as Theta(t). Its private submatrix is
the identity, exposing rank N of the split of the first 2N vertices
in the ordinary dyadic order rows, private columns, core columns
(padding preserves that split). Neither bounded host treewidth nor
our bounded rational-cut-width result in that order applies. The exact
bounded-degeneracy short-cycle algorithm of ICALP 2025 is
f(degeneracy) times the general cycle exponent; it does not supply
the input-linear guarantee here.
https://doi.org/10.4230/LIPIcs.ICALP.2025.124

In contrast, arbitrary one-prototype radius-two inputs include the
subdivision of an arbitrary graph plus a universal column; the
residual-pair graph then reproduces that arbitrary graph. In the
preceding exact C8 result there is a linear-size sparse C4-to-C8
reduction of this form (subtract C8s through the one universal
column using degree moments after bipartite double cover). The new
treewidth promise does not encompass that unstructured sparse C4
barrier. We claim a structural specialization, not a general graph
record, a new decomposition algorithm, or universal priority.

## Broader theorem-level corollary: bounded expansion

The explicit TD implementation is not necessary if the true mismatch
graph E (rather than its pair graph) is in any fixed bounded-expansion
class. Fix the promised shore. The same raw recovery and apex argument
show the recovered mismatch graph E' is a subgraph of E plus all edges
incident with the constant-sized D. A t-shallow minor of E' loses at
most |D| branch vertices upon deleting branch sets touching D. The rest
is a t-shallow minor of E, since the remaining branch sets, their
internal paths and their interconnections avoid D. Thus |D| additional
possible high-degree vertices increase the shallow-minor edge/vertex
ratio by at most |D|. This is uniformly bounded expansion.

Make a relational structure on E' with mismatch as the only binary
relation, plus unary shore, assigned prototype-type and prototype-bit
predicates. The Gaifman graph remains E'. The original bipartite
adjacency predicate is FO definable as the XOR of the mismatch predicate
and the prototype bit selected by the row type (in either shore
orientation). Substitute this predicate into the fixed FO formula
describing a labeled injective embedding, simple or induced.
Kazana–Segoufin, *First-order queries on classes of structures with
bounded expansion*, LMCS 16(1), 2020, Theorem 6.1 and Lemma 2.6, proves exact linear-time counting
of answer tuples, https://lmcs.episciences.org/6156. Therefore the same
raw-input guarantee follows, in the paper’s uniform-cost RAM model. The independently implemented
treewidth route above supplies the explicit bit bound. This is a transfer
of the cited meta-theorem, not an implemented bounded-expansion
counter. For structural context see Gajarský et al., *First-Order
Interpretations of Bounded Expansion Classes*, ACM TOCL (2020),
https://doi.org/10.1145/3382093. Here the representation is
recovered directly; it is not supplied by an abstract transduction.
For an instance outside the width promise but in this one,
take true mismatches to be the incidence graph of a growing square
grid: a row per grid edge mismatches on its two endpoints, on top of
one all-core prototype on disjoint universal columns. The mismatch
graph has bounded degree and unbounded treewidth; its pair graph
contains the grid. The dense universal core does not enter the
Gaifman graph of the recovered relational structure.

## Replay
Run Python 3.10+ with only the standard library:
  python3 -u replay.py | cmp - REPLAY.log
The independent fixture supplies path TDs with confusion apex sets as
an explicit implementation of the structural proof; the production
algorithm uses Bodlaender directly. The replay compares exact signed
DP expansion to literal injective enumeration, including both shores,
isolated roles, disconnected patterns, and forced cross nonedges.
It does not implement the persistent set tree or Bodlaender itself
and does not benchmark the bound.
