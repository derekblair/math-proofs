# Cubic graceful structure: distinguished bridges and an iterable two-edge patch

This does not solve the all-orders connected cubic graceful conjecture. The
finite assertions below are literal constructive certificates, not assertions
from capped-search failures. The two general statements are independently
provable by the elementary arguments below.

## Bridge states (exact) and a separation obstruction

Let G have M edges and prescribed bridge uv, with sides A (root u) and B
(root v). A graceful labeling with uv of difference M exists if and only if
there are injections a:A→[0,M−1], b:B→[0,M−1], both assigning 0 to their
root, such that each side has distinct edge differences, those two difference
sets partition [1,M−1], and their vertex masks satisfy
a(A) ∩ {M−t : t∈b(B)}=∅. Necessity restricts a global labeling with u=0,
v=M and reflects the B labels; sufficiency pastes a and M−b and uses the
bridge for the missing M. The zero orientation loses nothing by whole-graph
complementation. This gives an exact match key (complemented difference mask)
and a second compatibility check (disjoint reflected vertex masks); future
searches can cache all states of a rooted side at one fixed host M. We do not
claim the implemented per-instance depth-first backtracker uses such a cache
or that a cache guarantees a speedup.

The two masks cannot generally be replaced by separated difference intervals.
Every bridge side of a cubic graph is non-bipartite: if its parts have sizes
p and q with the root in the first part, equality of edge counts gives
3p−1=3q, impossible. All edges of difference >M/2 cross the cut of the vertex
labels at M/2. Therefore each bridge side must use a difference ≤floor(M/2);
more precisely it uses at least its edge-deletion distance to bipartiteness
such edges. In particular if the sides have equal size and m internal edges
each, M=2m+1, neither side can use all the differences [1,m], irrespective
of which difference the bridge has. This refutes the simple separated-prefix
gluing strategy for equal sides; it is not a counterexample to graceful
labeling or distinguished-bridge gracefulness.

At order 18 all 1,508 prescribed bridge instances (1,435 graph classes)
have a graceful labeling with that bridge assigned 27; at order 20 all
13,236 instances (12,671 classes) have one with that bridge assigned 30.
Completeness depends on the source catalogues audited in sibling directory
cubic-graceful18, not on the search cap. The original hard-graph selection
at order 20, based on the initial searched node cap, contained 15 bridged
graphs out of 26 versus 12,671 out of 510,489 in the full catalogue. This
23.24× enrichment is for that deterministic algorithm and graph order only.

## Iterable diamond expansion

Let G be simple and graceful with m edges, and an edge uv bearing vertex
labels 0,2 in that order. Remove uv. Introduce four vertices a,b,x,y and
edges ab, ax, ay, bx, by, ux, vy. Keep all old labels translated by 3, and
put labels 0,2,m+5,m+6 on a,b,x,y in that order. All old edges except uv
retain their differences. In the displayed order, the seven new edge
differences are 2,m+5,m+6,m+3,m+4,m+2,m+1. Hence gracefulness and label
injectivity are immediate. The replacement is simple; old degrees are
preserved, and each new vertex is cubic. The connected gadget supplies a
replacement path from u to v, so connectivity is preserved. Its center
edge still has labels 0,2, so the construction can be iterated without any
extra search, increasing the order by four each time. With a bridge as the
input edge, the two connectors are bridges, a literal two-edge interface
realized by the same table. The center edge is not generally a bridge.

A second iterable arm starts from edge labels 0,1, shifts all old labels
by 3, and puts (0,1,m+4,m+6) on the new diamond. The new differences
are 1,m+4,m+6,m+3,m+5,m+1,m+2. The 1,2 input admits a transition
to that arm: shift old labels by 2 and use the same diamond labels;
the shifted connector endpoint labels are again 3,4. Standard whole-graph complementation
also supplies reversed tails. As a known seed K4 can use labels 0,1,4,6
whose complement has an edge bearing 0,2, so the iterable class is unbounded
without any catalogue reliance. The controlled hard graph set also has 26/26
eligible seeds at order 20. Existing original labels already contain
eligible edges in 3,907 order-18 and 53,662 order-20 graph classes, without
searching for eligible relabelings in the others.

A preliminary search of Kennedy's primary record and the recent Gallian
survey identified no identical arithmetic template or all-bridge-major
variant at these orders, but these computations do not establish historical
priority. Related edge-replacement constructions in other labeling variants
are not evidence for this precise statement.

## Replay

With the original order-18/order-20 packet extracted as the sibling
`../cubic-graceful18`, run `python census.py` and
`python verify_structure.py`. The latter checks exact edge differences,
vertex label bounds, uniqueness, bridge coverage (including the leftover
prescribed targets), and exact concrete diamond expansion. `lean Diamond.lean`
checks shift/label separation and the seven-difference formulas in
ordinary Lean 4.27 (not the graph connectivity/coverage argument).
The three C++ backtrackers use the already-audited search core with fixed
bridge or seed restrictions; positive results are independently verified
without trusting that search. No negative result depends on exhaustiveness
of a capped search.

## Source targets for review

- [George Clare Kennedy, *An Algorithmic Exploration of Gracefully Labeling
  Cubic Graphs*, 2021](https://digitalcommons.macalester.edu/mathcs_honors/54/),
  public primary record for the original conjecture and finite verification
  through order 16; does not assert the boundary constraint used here.
- [Brinkmann, Goedgebeur, McKay, *Generation of Cubic Graphs*, 2011, Table 1](https://dmtcs.episciences.org/articles/551/download),
  independent count of all connected cubic isomorphism classes, with
  41,301 at order 18 and 510,489 at order 20.
- [Gallian, *A Dynamic Survey of Graph Labeling*, Nov. 2026](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf),
  survey locating the general conjecture and cataloguing related graph
  labeling operations; it is guidance for priority investigation, not a
  proof that this arithmetic patch is new.
- Primary paper for the conjecture: S. I. El-Zanati and L. Wannasit, *On
  graceful cubic graphs*, cited by Kennedy; its primary report considers
  small orders and certain structured families, not claimed here to be a
  complete audit of all prior edge-expansion techniques.
- The graph operation of replacing an edge by a diamond is known (e.g.
  Palmer, Read, and Robinson, [*Counting Claw-Free Cubic Graphs*
  (2002), §2](https://doi.org/10.1137/S0895480194274777)). The claim here is the explicit graceful-state-preserving
  labeling, not novelty of the graph operation itself. See also [Kyrie Johnson, *Constructing Graceful Graphs by Extending Paths from Graceful Graphs*](https://sites.math.duke.edu/~kjohnson/Extending%20paths%20from%20graceful%20graphs.pdf)
  for related graceful extension work, not asserted equivalent.

For the source-only checkout, first regenerate the two cubic catalogues and
ordinary label tables with the sibling replay scripts; put cubic18.g6,
cubic20.g6, labels18.txt, labels20.txt and remaining20.g6 together in one
input directory. Then run `bash replay_bridge.sh INPUT_DIRECTORY`.
This compiles three solvers, derives all requested distinguished bridges
from the two full catalogues, regenerates the certificates, and runs the
independent checker. No large data or compiler executables are required in
the Git tree. The 3,907 and 53,662 numbers above count the original labels
with the specific (0,2) edge or its complemented counterpart, not every
type of admissible seed.

### Classification of the uniform exterior-slot template

Restrict to m ≥ 6, translate every old vertex label by an integer s in
[0,6], and require the four new labels to lie outside the entire translated
interval [s,m+s]. Assume the center edge restores the removed difference and
the six other new edges realize m+1 through m+6. Differences between two
labels on the same exterior side are at most 5, so the centers lie on one
side and both terminals on the other. Reflect the whole labeling to make the
centers low (equivalently, first complement the old labeling), swap the
centers if needed, and order the connectors by increasing old endpoints.
Then the low labels are a<b<s, the high labels m+x,m+y have s<x,y≤6,
and the old shifted labels p<q satisfy s≤p<x and q<y. The center restores
the removed difference iff b−a=q−p. The six distinct offsets are
x−a, x−b, y−a, y−b, x−p, y−q. These exact natural-number inequalities
give only the three displayed templates; `lean DiamondExterior.lean`
checks the exhaustive implication in the ordinary kernel. This does not
exclude templates exploiting unoccupied interior slots, more general label transformations,
another ordering of the small restored edge, or other gadgets.
