# Excluding three-vertex separators in the tilted CH triangle core

**Result.** If the directed-triangle Caccetta–Häggkvist conjecture fails,
a minimum-order arc-maximal *tilted* counterexample has a 4-vertex-connected
underlying graph. This is about ordinary undirected vertex connectivity,
not strong vertex-connectivity of the orientation. It neither settles CH3
nor excludes arbitrary separators of size four and above.

Here a tilted violation on a directed-triangle-free orientation has
positive weights w, total W, and 3w(N⁺v)+w(v)>W for every vertex.
It is equivalent to CH3 failure by finite rational blowup (see the
sibling tilted-prime proof). Scale weights so every row score is ≥1 and
W<1. Every proper nonempty induced vertex set U then has some v∈U
with 3w(N⁺(v)∩U)+w(v)≤w(U). Otherwise U is a smaller tilted violation.
Arc-maximality ensures every nonadjacent pair has a directed two-edge
path in each direction. Both facts are used; no directed regularity,
flag-algebra numerical threshold or canonical weight equality is used.

## From a three-separator to finitely many exact templates

Delete a separator K={0,1,2}. Each nonempty connected component of
the underlying graph minus K is split into signature classes. A
vertex's three coordinates record + (outgoing to its separator vertex),
− (incoming) or 0 (nonadjacent). Vertices of different components
are nonadjacent. Both of their directed two-edge paths must use K;
therefore every signature has both + and −, and signatures from
different components must have coordinate (+,−) and coordinate (−,+).
A finite check on the 12 possible signatures shows that four pairwise
compatible signatures do not exist. Thus only two or three components
need enumeration.

For every compatible tuple of nonempty signature sets, enumerate the
27 possible orientations on K (each pair absent or directed one way).
Reject a template exactly when its prescribed arcs contain a directed
triangle, or when a missing pair in K cannot have both two-edge paths.
All those paths and triangle tests inside the prescribed pattern
involve only K or one signature class plus two K vertices. This
leaves 320 labeled-coordinate templates. Components are unordered;
each class has arbitrary positive mass and may contain arbitrarily
many vertices. Hence this is not a fixed small-order search.

Form an upper-envelope matrix R with one row and column per class
or separator singleton. Its diagonal is 1; the other coefficients
are 3 on possible forward arcs and 0 otherwise. Separator incidences
are prescribed; across components arcs are absent; within a
component, arcs between distinct classes are allowed unless ruled
out by a directed triangle via a separator vertex. This envelope may
allow both directions between classes; it is a relaxation, not
asserted to be a digraph. For a class row, select a vertex in that
class whose score inside the class is bounded by its total mass
(using the proper induced subset fact). Then the class mass vector
must satisfy Rw≥1. Separator rows satisfy this without relaxation.

The decisive strengthening uses **every proper union U of classes
and separator singletons**. Minimality gives a vertex in U with
score inside U at most its total mass. For at least one of the rows
i of U, the vector therefore satisfies the linear inequality obtained
from row i of R by replacing all coefficients in columns U by 1.
These are disjunctions; an actual graph yields a branch in each.
There is no need to know which vertex or class supplies the witness.

Each branch tree in certs.json terminates at a nonnegative rational
dual vector d with sum ≥1, and all columns of dᵀR ≤1 for the current
row list. Thus 1≤dᵀ1≤dᵀRw≤sum(w), incompatible with W<1.
There are 297 branch nodes, 545 rational leaves, and 541 distinct
integer-scaled leaf matrices; all 320 templates are eliminated.

## Smaller separators and unrestricted mass lower bound

The core has at least five vertices: a complete underlying graph
would be a triangle-free tournament with a sink; a missing pair in
a saturated orientation forces an induced C4, and a pure C4 cannot
be a violation by summing. Zero- and one-vertex separators are
impossible in a saturated orientation: a cross pair would need two oppositely directed
two-edge paths with distinct middle vertices. If there is a cut
of size two, fixing a cross pair forces the two possible opposite
signatures, so no third component exists and within each component
the signature is uniform. Each component is a module. The tilted
minimal core is module-prime (contract a module to its total
weight using an internal witness), so both components are
singletons. The resulting graph is C4, which has no tilted
violation by summing its four tight-type inequalities. 

For any separator K of arbitrary size splitting the underlying graph
into k≥2 components C_i, apply the induced-subset witness separately
to each component. This gives 1≤w(C_i)+3w(K). Summing yields
`w(K) ≥ (k−W)/(3k−1)`.
In particular a disconnecting set has mass >1/5 in the case k=2
(and >1/4 if k=3). The same bound applies to both canonical masses
because the reverse orientation with canonical y is also a
minimum-order tilted violation. These inequalities alone do not
give the cardinality-three exclusion.

## Replay and prior work

```sh
bash replay_lean.sh
```

The pure Python verifier independently regenerates the signatures,
the entire template set, all required branching disjunctions, and
all linear certificates using Python integers and Fraction. The
optional proposer (`OPENBLAS_NUM_THREADS=1 python makecert.py`) uses
SciPy, but exact arithmetic is the acceptance criterion. Lean checks
all 541 distinct leaf coefficient arrays in the ordinary kernel, an
axiom-free 12-signature no-four-components computation, and the
generic dual certificate inequality over rationals. The graph-to-
template reduction and the global coverage of the branch trees have
not been formalized in Lean.

[Razborov, Theorem 3.2](https://arxiv.org/abs/1107.2247) already uses
edge-maximality and the induced directed C4 diagonal mechanism.
[Shen–Gregory, *On the Girth of Digraphs with High Connectivity*](https://combinatorialpress.com/article/ars/Volume%20060/volume-60-paper-16.pdf)
concerns strong directed connectivity versus minimum degree and is
not a prior four-underlying-connectivity result. No identical
tilted signed-separator argument was found in this preliminary
primary-source review; historical priority remains unverified.

The replay regenerates the larger Lean leaf file outside the source tree and
checks its exact digest before compiling it. Use Lean 4.27.0 and the repository's
pinned Mathlib (a3a10db0e9d66acbebf76c5e6a135066525ac900), with either
MATHLIB_ROOT or an appropriate LEAN_PATH. The generator's graph-to-branch
coverage is independently checked in Python, not assumed by Lean.
