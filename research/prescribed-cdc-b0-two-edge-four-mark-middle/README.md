# Two-edge B=0 core, disjoint small ends and a support-four middle twig

If a robust six-mark tree has a path of exactly two common edges,
and both exterior-arm pairs partition the six marks into groups
(3,3) or (2,4), then a middle twig with exactly four
marks cannot give a no-flow tree. Leaf multiplicities and the
size of each of the five arms are unrestricted. This does not
cover overlapping endpoint supports or arbitrary lengths. It
assumes the earlier proved ordinary robust five-mark theorem.

## Exact interface and compression

A stem-normalized branch profile is the set of exact attainable
Klein-four loads with stem colour A. Match the two sides of the
right common edge in the same A gauge. One side is a single
endpoint fork; the other is an endpoint fork subsequently grafted
at the middle vertex to its literal four-support twig. Each profile
operation enumerates the two actual child colour orders, not
projections. When the two endpoint arms' supports are disjoint,
their load combination may use bitwise OR in packed coordinates,
which is exactly XOR. The common-edge stem profile total forces
the omitted sixth coordinate. At each endpoint and at the middle,
propagate both actual pinned marker-cut minima, clipped at four.
All 31 nontrivial masks are checked in both orientations via paired
caps. At the final midpoint the minimum under free side is exactly
the minimum of the two sums of matching pins (an opposite pin
requires one extra edge and neither paired difference exceeds one).
Lean separately verifies this small cap arithmetic.

The ordinary four-mark table contains all actual nonfull branch
types and their literal cap4 vectors up to simultaneous relabeling;
this is the already replayed 2871-state certificate. Any original
rooted subtree with a pure Klein-pair translation period excludes
the no-flow assumption: merge that pair in the whole graph,
preserving actual robustness, solve the ordinary robust five-mark
case, and split the two equal-and-opposite errors by translating
the rooted profile at its fixed stem. FULL on support at least two
is a special case. Applying this pruning only to actual profiles
leaves 58 locally labelled size-three and 9011 size-four
profiles. Per-profile cut information is kept as coordinatewise
Pareto upper pairs, covering all actual cut vectors. Introducing
independent upper-pair choices at different masks can only add
possible robust candidates; it never asserts physical realizability.

For speed, assign every exact profile to an inclusion-minimal
contained stencil of the same support. The membership assignment
is carried out on all exact inputs, giving six stencils on three
marks and 201 on four. The asymmetric run keeps all three
two-mark twig types unchanged at both stages. The (2,4)/(2,4)
run also coarsens the three two-mark types to one stencil. A stencil's cap vector uses the coordinatewise
Pareto union of its members' cut bounds, so the stencil has both
a lower profile and an upper cut summary simultaneously. Replace
all five arms by those stencils for the first pass. A contact under
the lower profiles or a failed cut under upper caps excludes that
case. Then refine each survivor by the Cartesian product of the
exact five member profiles, pruning each partial assignment only
when even its remaining conservative colors/cuts already exclude
it. No conclusion is made about any further replacement by a
periodic stencil. At a leaf of that refinement the colors are the
actual exact profiles; cut bounds can still err only upward.

## Finite coverage and outcome

Fix the left partition and use all arm relabelings preserving the
two left label groups, allowing their exchange. Vary the right
3+3 partition and the four-label middle set. Independent occupancy
matrices of left/right/twig memberships give seven relative cases for two (3,3) ends and ten relative
cases for the (2,4)/(3,3) case and sixteen for two (2,4) ends.
The complete coarse scan checks 1,823,472 tuples. Of 217 coarse
cut-feasible disjoint tuples, 216 have the same endpoint partition
and the other is a crossed partition. Exhaustive refinement tests
42,341 cut-feasible search nodes; no exact disjoint choice survives.
For the asymmetric case there are 43,633,080 coarse tuples,
212 candidates and 188,554 cut-feasible refinement nodes,
again with no survivors. The (2,4)/(2,4) case has 129,929,616
coarse tuples, 315 candidates and 33,401 cut-feasible
refinement nodes, with no survivors. It uses an explicit budget that returns UNKNOWN, not success, if
exceeded. This is a genuine extension of the previous two-edge
middle-support-one/two/three packets. The exhaustive table work is
external exact C++; only the cut arithmetic is checked in Lean.

Replay: LE=/path/to/lean ./replay.sh with Lean 4.27.0, Python3 and
GCC. All inputs to these terminal checks are included. Catalogue
provenance is independently checked in the adjacent new
six-mark-proper-four-center-private archive.
