# Suppressing every codegree-two edge in a minimal triangle-Ramsey core

Let F be edge-minimal without a two-edge-coloring avoiding monochromatic
triangles. View its triangles as ternary not-all-equal (NAE) constraints
whose variables are graph edges. Every variable appears at least twice:
color F minus that edge and then choose a color satisfying its sole
constraint if there is one. Let D have the triangles as vertices; each
codegree-two edge of F joins its two incident triangles in D.

## 1. The low dual is a forest

Distinct triangles share at most one graph edge, so D has no loops or
parallel edges. Suppose D has a simple cycle. Delete one of its variable
edges from F and take a good coloring by minimality. Change only the
variables of the cycle. All constraints that see any such variable are
cycle triangles, each with exactly two cycle variables and one other
already fixed variable. If the cycle is even, alternate the colors of
the cycle variables. If it is odd, choose one triangle and let its two
cycle variables coincide in the color opposite its fixed variable,
alternating around the remainder. Every triangle is now good, contrary
to minimality. This does not assume a cyclic ordering of the vertices of
F on the cycle of D.

## 2. Exact signed NAE quotient

Keep all variables of codegree at least three. Each component T of D
has s constraint vertices and s−1 internal variables. Its exterior
has s+2 *occurrences* of retained variables, with repetitions allowed
across distinct constraint vertices. Fix a root triangle. Sign each
exterior occurrence by depth parity of its triangle (complement at odd
depth). Then an assignment to the retained variables extends across T
if and only if that signed list is not monochromatic. This quotient
preserves satisfiability globally since internal variables of distinct
trees are disjoint and have no other occurrences.

Proof without a forbidden-pattern approximation: a branch from a
triangle to its parent admits either both parent-edge colors or exactly
one. Under a fixed boundary assignment, it is forced precisely when
the signed exterior list below the branch is monochromatic, and then
its parent-edge color is the opposite of the monochromatic signed
color measured relative to that branch triangle. To check, each of
the two child slots is either a fixed exterior color or the allowed
colors of a child branch. If either slot is free, or both fixed colors
differ, either parent color works. If both slots force the same color,
the parent color must be the opposite. Changing the reference depth
by one complements all signed colors in the descendant branch.
At the root there are three slots instead of two, and infeasibility
is exactly three equal fixed colors. All choices in the proof are
constructive and independent on distinct child subtrees.

## 3. Minimality forbids complementary repetitions and certain subsumptions

For any T with an internal variable, the quotient constraint of T
cannot follow from the quotient constraints of all other components.
Otherwise delete one internal edge-variable of T and color the resulting
subgraph by minimality. No other component loses a triangle. The retained
colors in this coloring satisfy every other quotient constraint, hence
also the one for T by assumption. Extending across the entire forest
gives a good coloring of F, a contradiction. In particular, no retained
graph edge can occur in two triangles of the same tree at *opposite*
tree parity: these would supply both signs of one variable and make
that tree's clause vacuously satisfied. Repeated same-parity occurrences
can be deduplicated. Nor can any tree with an internal variable have
a deduplicated signed literal set containing that of another tree,
up to complementing all signs on one side, since the smaller NAE
constraint implies the larger one. A singleton triangle has no such
low-variable deletion certificate; no clause irredundancy claim is
made for it.

This gives an exact, fast compression and necessary structure for the
remaining graph cases of Erdős #151, not their resolution. The proofs
apply to any simple edge-minimal triangle-Ramsey graph, including the
K4-free cores at issue here. `LowDual.lean` verifies the exact
arbitrary-height branch and signed root rules by induction. Graph-to-forest extraction and
irredundancy consequences are proved here in writing. This uses
the triangle-hypergraph viewpoint related to [Seymour's minimal
non-two-colorable hypergraph theorem](https://doi.org/10.1093/qmath/25.1.303);
it does not assume the stronger graph statements follow from his global
triangle count. The graph lemma should not be identified with the
published Bikov minimum link degree bound.

## Prior work and exact scope

Jun Yue's [Three-critical hypergraphs of maximum local edge connectivity
two, Lemma 2.6](https://arxiv.org/html/2611.07856v1) uses the same even/odd
cycle recoloring in a one-high-vertex setting and also studies branch
extension there. The present use of that elementary argument is not a
claim that the recoloring technique is new. The reusable artifact here
is the explicit, kernel-checked arbitrary-depth signed NAE compression
and its necessary graph-core constraint for any number of high edges.
No publication-priority claim is attached to this lemma.
