# Four-vertex cut: exact exclusion of three or more components

Suppose the directed-triangle Caccetta–Häggkvist conjecture is false.
Select a smallest-order, arc-maximal positive tilted violation as in
the earlier weighted reduction, with all row scores at least one
and W<1. The previous four-connectivity certificate implies that any
underlying four-vertex separator K is a minimum separator. The result
here is that **deleting K yields exactly two components**. This does not
exclude a four-vertex separator and is not an unqualified five-connectivity
claim.

Each component of D−K must collectively touch all four points of K.
If it did not touch s∈K, deleting just K−{s} would disconnect it
from the other components, contradicting four-connectivity. Each vertex
of a component has a ternary signature of its incidences to K
(1 outgoing, −1 incoming, 0 nonadjacent). Arc-maximal triangle-freeness
requires every nonadjacent pair to have a directed two-path in both
directions. Across components both two-paths must use K. Thus each
signature has both signs, and two signatures in different components
must contain both opposite pairs (1,−1), (−1,1) in their aligned
coordinates. This compatibility graph has 50 types, clique number 6.

For each k=3,4,5,6, enumerate unordered collections of k nonempty
signature sets, each touching all four coordinates collectively and
pairwise cross-compatible. Choose the least signature in each block:
these must be a compatible clique, ordered strictly since one
signature is never compatible with itself. For each such representative
clique recursively add only larger signatures compatible across
blocks. Independent exact replay finds respectively
110,418; 1,078; 21; 1 families before coordinate permutation, and
5,235; 85; 3; 1 after canonicalizing over all 24 permutations.
No assumption about actual class cardinalities is made.

For every support, enumerate three choices for each of the six
separator pairs. Reject prescribed directed triangles, and missing
separator pairs lacking a two-path in either direction in the
prescribed support. Build the upper-envelope matrix R with one column
and row for each signature class and each separator singleton:
diagonal coefficient 1; off-diagonal coefficient 3 for possible
outgoing incidence and 0 otherwise. Across components all such
coefficients are zero. Inside a component between different classes,
the arc is forbidden only if it would form a directed triangle
through a separator vertex. The upper envelope may contain digons,
which are permitted as a relaxation.

For each row, the proper-induced-subset minimality witness in that
class has internal score at most the class mass, so Rw≥1. For
every proper union U of full classes and separator singleton groups,
a similar internal witness lies in one of U's classes. Thus some
row indexed by U is still ≥1 after replacing **all** coefficients
in U's columns by 1. These row disjunctions hold in every actual graph.
The exact branch proof chooses such a union at a time and refutes
every possible witness class. A leaf certificate is a nonnegative
rational y with sum≥1, and every component of y^T R≤1 for the current
row list. Multiplication and summation would give sum(w)≥1.

| Components | Accepted templates | Branch nodes | Exact rational leaves |
| --- | ---: | ---: | ---: |
| 3 | 5,267 | 4,659 | 9,802 |
| 4 | 85 | 1 | 85 |
| 5 | 3 | 0 | 3 |
| 6 | 1 | 0 | 1 |

Full theorem scope: any hypothetical minimum normalized core that is
already 4-connected cannot exhibit a cut of size four with at least
three components. This is an all-orders statement because each mass
variable can represent arbitrarily many actual vertices.

## Two-component branch, remaining

The compatibility graph has 200 distinct intersections of
neighborhoods and 99 unordered maximal biclique supports without
further separator restrictions. A Möbius count (`size2.py`) gives
**210,751,987** unordered compatible nonempty support pairs with
all-four-coordinate coverage, before separator orientation choices.
For fixed allowed separator arcs, keep only types that do not create
a prescribed triangle; every compatible pair of supports extends to
a maximal concept under mutual common-neighborhood closure within
that universe. With 32 triangle-free separator orientation classes
(up to vertex permutation) and prescribed missing-pair tests this
leaves 298 *maximal envelopes*, but not 298 fixed support choices.

A guarded CEGIS prototype in `shard2.py` permits each optional class
either absent (mass zero) or subject to its row. For proper-union
constraints with optional classes it branches on the witness row,
or the union actually being empty/full when possible. It also uses
minimum-support slack rows: every actual vertex weight is at least
(1−W)/2, since otherwise deletion leaves every surviving row's strict
margin positive. Thus each mandatory separator point, active class,
and per-component group of classes touching a particular separator
coordinate carries at least that slack mass. The coarse one-direction
relaxation has an exact surviving example with mass 1831/1839
(see `control.py`); the reverse all-union constraints on its same
support are contradictory. These are relaxation diagnostics, not
a graph counterexample or a proof for all 298 envelopes.

## Replay

`python verify4.py` regenerates all k≥3 cases and verifies the full
tree data using only Python integers and Fraction. The proposer's
SciPy is not used by verifier. `lean Sig4.lean` checks the finite
signature/clique computation in the ordinary kernel, axiom-free.
`lean Sound.lean` with mathlib checks the general rational dual
inequality (standard axioms only); the graph reduction and all
branch trees are not fully formalized in Lean. The earlier k=3
separator result and its attribution are in `PreviousThreeCut.md`.
