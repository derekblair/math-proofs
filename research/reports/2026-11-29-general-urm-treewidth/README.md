# Uniquely restricted matching in single-log-exponential treewidth time

**Draft theorem (written proof, partial formalization).** On an arbitrary simple undirected graph of treewidth $t$,
a maximum uniquely restricted matching can be found deterministically
in $2^{O(t\log(t+2))}n^{O(1)}$ time. The same bound, polynomial in
weight bit length, holds for binary signed integer edge weights.
The input need not be bipartite. This is a draft written solution to the general-graph exponent question in Philip–Vågset, SoCG 2026. The complete complexity theorem does not yet have a Lean proof.

A matching is *uniquely restricted* if it is the unique perfect matching
of its induced endpoint graph. The weighted version maximizes the sum
of actual selected matching-edge weights; the proof does not use these
objective weights in the greedy forests below.

## 1. Greedy forest certificate for a uniquely restricted matching

For a graph $H$ with a specified perfect matching $M$, assign
each endpoint of a matching edge the same rational rank $\lambda$.
For an edge $xy$ of $H$, define the score, with descending
lexicographic priority,

$$
s(xy)=(\min(\lambda(x),\lambda(y)),\,\mathbf{1}[xy\notin M]).
$$
At a given rank, unselected edges precede the selected matching edges.
Call a forest *greedy* if it is produced by descending Kruskal,
with any total tie order within each score class. In particular it
spans each component, regardless of the numerical realization of
the scores.

**Lemma 1.** The matching $M$ is unique if and only if some assignment
of ranks makes a greedy forest contain every member of $M$.
For any fixed ranks it is immaterial which internal tie order is used
for the existential test “contains every selected edge”.

First suppose all matching pairs have distinct ranks. Just before
processing $e=xy\in M$ of rank $r$, the set of earlier edges (accepted
or not) is exactly all edges except $e$ in the graph induced by endpoints
of pairs of rank at least $r$. Kruskal has the same connectivity as
all earlier edges. Thus $e$ is accepted if and only if it is a bridge
in this induced graph. By Kotzig's theorem, whenever a nonempty graph
has a unique perfect matching, one of its matching edges is a bridge. Delete
the endpoints of such an edge; uniqueness is preserved, because an
alternative perfect matching of the remainder would extend by the
deleted edge. Repeating gives the required low-to-high bridge-removal
order. Conversely, when a bridge belongs to a perfect matching, it is
forced in every perfect matching: after deleting the bridge, both of
its newly separated sides in that connected component have odd order.
Induction along the rank order proves uniqueness.

The converse holds even if matching-pair ranks tie. Suppose all matching
edges survive under a total tie order, and within each tied pair-rank
group give those pairs distinct rational ranks in the same descending
order in which their matching edges were processed. Keep the ordering
between original rank groups. For each selected edge, an edge earlier
after the refinement was also earlier before: previously lower minimum
rank stays lower; previously tied unselected edges already preceded
all selected edges at that rank; and the order among previously tied
selected edges is preserved exactly. By the same connectivity test,
each selected edge survives after refinement. Therefore permitting
ties introduces no false positive. Finally every greedy forest has the
same number of edges in each score class: the number from scores at
least any threshold is the graphic rank of that threshold subgraph.
Every score class consists entirely of selected or entirely of unselected
edges. Hence if one greedy forest contains all selected edges, all
of them do, even when individual tie decisions differ.

Kotzig's bridge theorem, and the corresponding recursive characterization,
are given as Theorems 2.3–2.4 of Nguyễn,
[*Unique perfect matchings and proof nets*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2018.25).

## 2. Small boundary summary of greedy forests with selected-edge checks

Graphs in this section have edge scores taken from an ordered set;
a score includes the selected/non-selected bit as above. Both the order
and equality of scores matter. Edges from different pieces remain distinct
(so contracted summaries may have parallel edges). A piece may have any
isolated vertices, including isolated boundary vertices.

**Threshold substitution.** A greedy forest $F$ of a piece $H$
has the same connectivity as $H$ at every score threshold. Therefore
replacing $H$ by $F$ before adding arbitrary external edges leaves
the connected-component partition at each threshold unchanged: simply
replace each maximal subwalk through $H$ by an $F$-walk at that
threshold. Vertex sets are unchanged in this comparison. Thus the
combined graph has the same per-score greedy-forest edge counts before
and after substitution. If $F$ contains all selected edges, the
total number of available selected edges at each score also agrees,
so inspecting whether all selected edges in the substituted graph
survive is exact. If no greedy forest of $H$ contains all selected
edges, then no future graph extending this choice of ranks and selections
can repair it: running fixed-tie Kruskal on the larger graph only adds
possible earlier connectivity, so a rejected edge of $H$ remains
rejected. This last monotonicity is independent of ties, since the
choice “some/all tie orders” is equivalent at each fixed rank assignment.

**Boundary compression.** Let $F$ be a forest and let $B$ be its
terminal set. In each component keep the minimal subtree spanning its
terminals (or just its one terminal; or nothing for zero terminals).
Delete pendant material outside these subtrees, then suppress every
nonterminal vertex of degree two. Label each resulting segment edge by
the minimum score on the original segment, including the selected bit
of this minimum score. Ties at the minimum are all the same type because
the bit is part of the score. Keep isolated terminals. All nonterminal
vertices of the compressed forest have degree at least three; hence
the number of vertices, edges, and edge-score rank tokens is $O(|B|)$.

Now let an exterior graph meet $F$ only at $B$. Pruned material is
the union of entirely untouched components and trees joined at most
at one vertex; their edges are bridges after adjoining the exterior
graph, so none can be discarded. In a spanning forest of the union,
a maximal nonterminal degree-two segment $P$ can lose at most one
edge: two cuts isolate the interval of interior vertices between them
from the component it originally belongs to. Retaining all of $P$
represents keeping the compressed edge; cutting $P$ once represents
discarding it. Conversely, any spanning forest of the compressed union
lifts to a spanning forest by keeping every retained segment, opening
each omitted one at one edge, and reinstating all pruned material.
Whenever a segment must be opened, discarding one minimum-score edge
is optimal independently of other segments. Comparing score multisets
in descending lexicographic order (equivalently using Kruskal), this
establishes that a greedy forest of the compressed union lifts to a
greedy forest of the full union. In particular:
- to test loss of a selected edge, reject exactly if a discarded
  compressed edge has selected type;
- every dropped compressed edge opens a segment at a minimum-score edge,
  leaving only branches with no internal terminals, and these disappear
  when recompressing;
- every retained compressed edge retains its full original segment.

No internal ranks of surviving segment paths need to be kept apart
from their minimum-score rank. These statements also apply when the
exterior graph is another piece summarized by the same operation:
use threshold substitution for the two full forests, then replace
their internally disjoint (outside $B$) segments simultaneously.

## 3. Dynamic program

Use a rooted nice tree decomposition with empty root and leaves,
with an introduce-edge node for each input edge, used exactly once.
Let $H_x$ be the graph of vertices occurring in the subtree of node
$x$ and all input edges introduced there. The forgotten vertices
cannot be adjacent to anything in the rest of the computation except
through the current bag.

A witness for a state consists of:
- a chosen subset of *active* vertices of $H_x$ (eventually the endpoints
  of the sought matching);
- a partial matching $M_x$ using edges introduced in $H_x$, whose
  endpoints are active, covering every forgotten active vertex;
- a rank for every active vertex, with equal ranks across each selected
  edge;
- a greedy forest of the active-induced part of $H_x$, with scores
  computed from the specified partial matching, that contains **all**
  selected edges.

The state retains active status and the selected-degree bit on each
bag vertex; the compressed greedy forest with the active bag vertices
as terminals; and the total preorder on rank tokens. Tokens comprise
one per active bag vertex and one per compressed forest edge, the
latter's *minimum rank* (the selected bit is stored separately).
Anonymous Steiner vertices are stored only up to isomorphism preserving
the bag labels. The dynamic-programming value is the greatest sum of
selected objective weights over all witnesses retained for the state,
with backpointers.

Operations:

1. **Introduce vertex.** Decide active/inactive. If active, add an
   isolated terminal with degree bit zero, and insert its rank into
   any existing equivalence class or into a new class in any gap of
   the weak order.
2. **Introduce edge $uv$.** If an endpoint is inactive, ignore it.
   Otherwise branch on whether the edge is selected, permitting selection
   only when both degree bits are zero and their rank tokens equal.
   A selected branch updates the degree bits and adds its objective
   weight. Insert a scored ordinary edge into the compressed forest,
   run Kruskal (arbitrary tie breaks), and reject if any discarded
   edge is of selected type. Recompress and restrict the preorder
   to retained tokens.
3. **Forget vertex.** An active vertex may be forgotten only if its
   selected degree is one. Stop treating it as a terminal, prune
   and suppress afresh, and restrict the rank order to tokens still
   recorded. No new cycles are created. If minimum-score edges tie,
   their selection type is identical.
4. **Join.** Active bits must match; selected-degree bits sum and
   must stay at most one. Identify equally labeled active bag vertices
   and keep each child's anonymous forest vertices distinct. Enumerate
   the common extensions of the two weak orders on their token sets,
   with shared active-vertex tokens identified and both child orders
   preserved **exactly**. For each such merged preorder compute
   the greedy forest of the union of the two compressed forests,
   rejecting any discarded selected type. Recompress, restrict orders,
   and add the objective weights (the child edge sets are disjoint).

### Exactness of rank handling

A state specifies only the relation among retained values, not their
magnitudes or their relation to dropped tokens. Given any child witness,
the native values of the retained tokens can be moved to any ordered
rational list realizing its preorder by an order-preserving relabeling.
First map the finitely many visible distinct rational ranks to the
prescribed distinct target ranks; extend this map to all hidden ranks
strictly between consecutive visible groups, and to unbounded end gaps,
using density of the rationals. Hidden ranks equal to a visible one
follow its image. This preserves all edge-score comparisons inside the
child and its chosen greedy forest.

At a join the children intersect in the bag only, hence they have no
hidden rank value that is required to agree because of a shared vertex.
They can independently relabel all hidden ranks into the shared chosen
preorder without violating any constraints. Distinct child-private
values may coincide globally unless a recorded order requires otherwise;
ties are allowed by Lemma 1. Any future comparison to a forgotten
rank that could matter for forest replacement is represented by the
retained minimum token of its segment. For completeness, a
witness's actual global ranks induce one of the enumerated orders.

### Induction and optimization

All transitions produce genuine full-piece witnesses by relabeling
representatives, threshold substitution, and lifting greedy forests
from compressed unions as above. For completeness it is not necessary
to realize every prescribed tie-dependent summary: fix any feasible
global matching and successful ranks. At every node restrict this
matching and ranks to the piece. No greedy forest of that piece rejects
a selected edge, since rejection would persist in the full graph.
Run the transitions for these fixed choices and for their induced
relative rank orders, taking the summary resulting from the chosen
tie rule. Inductively the resulting summary is a genuine partial
greedy forest and has no selected loss, regardless of tie choices.
A compatible visible order exists at each join by restriction of the
fixed global ranks. This constructs a surviving abstract state at
each node along the chosen global matching.

For optimization, the table may replace any such partial witness by
a higher-valued representative of its state. The same recorded
transition still works: rank relabeling realizes the same merged order,
all future edge-selection constraints that meet the outside are the
recorded active and degree bits, and the compressed forest determines
all subsequent greedy-loss tests and recompressions. One can fix a
tie rule on each abstract labeled compressed graph, with arbitrary
canonical relabeling of anonymous vertices as needed. Consequently the
fixed global matching yields a table root value at least its score.
Soundness gives the reverse bound.

At the empty root every active vertex has selected degree one, so the
selected edges are a perfect matching of their active-induced graph.
The root witness is valid exactly for uniquely restricted matchings
by Lemma 1. The empty matching is allowed and guarantees feasibility.
All selected edges may be recovered by backtracking.

### Size bound

For a bag of size $b$, a forest on $O(b)$ vertices, its labels
and selection bits, its active and degree bits, and a weak order on
$O(b)$ tokens all have $2^{O(b\log(b+2))}$ possibilities. For
instance enumerate arbitrary labeled forests on $O(b)$ vertices
and canonicalize over anonymous-vertex renamings; both enumeration
and the factorial canonicalization fit this bound. A join enumerates
two state choices and a weak order on the union of their $O(b)$
tokens, part of the same asymptotic bound, and operates on graphs
of $O(b)$ vertices and edges. Arithmetic on summed objective weights
is polynomial in the input bit length. The [Bodlaender et al. single-exponential
constant-factor treewidth approximation](https://arxiv.org/abs/1304.6321) supplies a decomposition of
width $O(t+1)$ if not given; then normalize it in polynomial time.
The unweighted optimizer, using ordinary unit-cost word operations and
backpointers rather than copying witnesses, in fact has linear dependence
on graph size up to the displayed parameter factor. The cited
single-exponential decomposition routine returns at most $2^{O(t)} n$
bags simply by its output-time bound. For $L$ given bags of width
$O(t)$, nice normalization uses $O((t+1)L+m)$ nodes. To find one
owner bag for each input edge without a full scan per edge, list all
vertex pairs in every original bag and radix-sort those labelled pairs
together with the input edge list, using vertex names in $[n]$.
This takes $O((t+1)^2L+n+m)$ deterministic word operations.
Table indexing and transitions then have a parameter-only overhead.
Consequently the unweighted time is $2^{O(t\log(t+2))}(n+m+1)$
on this model after constructing a decomposition, or
$2^{O(t\log(t+2))}(L+n+m+1)$ when using a supplied one. For signed
binary objective weights, arithmetic instead contributes polynomial bit
cost. The reference replay is not an optimized implementation of this
word-RAM bound. This proves the theorem.

## 4. Prior context and tightness

Chaudhary, Sau, and Zehavi,
[*A Parameterized Perspective on Uniquely Restricted Matchings*](https://arxiv.org/pdf/2508.12004),
Theorem 3 and §1.3, give a $2^{O(t^2)}n$-time algorithm for general
graphs and ask for subquadratic exponent. Philip and Vågset,
[*ETH-Tight Complexity of Optimal Morse Matching on Bounded-Treewidth Complexes*](https://arxiv.org/html/2603.05406v2#S5),
§5 and Table 1, distinguish general URM from the bipartite case and
specifically leave open whether general graphs admit
$2^{O(t\log t)}n^{O(1)}$ time. Their ETH lower bound already applies
to degree-four bipartite graphs, so it applies to general URM and
matches the dependence proved here. Their acyclic-digraph ordering
transfer does not directly handle odd blossoms in nonbipartite graphs.

The structural work of Maxim A. Babenko,
[*Acyclic Bidirected and Skew-Symmetric Graphs: Algorithms and Structure*](https://arxiv.org/abs/math/0607547),
describes weak acyclicity and decompositions into strongly acyclic
pieces in connection with testing uniqueness of a *specified* matching.
The present certificate instead uses ranks from matched bridges and
ordinary undirected greedy forests; the optimization DP does not
assume directed regular-cycle tests are equivalent to plain digraph
acyclicity.

## 5. Exact counts and sampling

The [signed counting extension](SIGNED-COUNTING.md) retains the same exponent while exactly counting URMs by cardinality or counting and uniformly sampling matchings attaining the maximum signed binary objective. It uses cancellations over simultaneous matching-bridge removal batches, not the number of rank certificates. Its histogram and conditioned unranking replays are independent of the earlier optimization tests.

## 6. Verification and reproduction

Run `bash check.sh /path/to/math-proofs/lean` with the repository's Lean toolchain. The full canonical,
join-capable Python implementation checks 137 optimum weights against
literal enumeration, including signed 91-bit weights and a nonbipartite
two-triangles bridge example. The independent audit checks 4,113 induced
graphs with a fixed perfect matching, 10,000 tied-score gluings, and 160
complete small path-order DP comparisons through graph order ten. The
path-order audit deliberately retains noncanonical internal identifiers
and is not presented as the fixed-parameter implementation.

Lean verifies the earlier-prefix Kruskal connectivity invariant,
threshold connectivity under degree-two minimum-capacity suppression,
and preservation of matching-edge survival under the tied-rank refinement.
For a finite simple graph with a given matching involution, the
cohort certificate is now equivalent to uniqueness. The reverse direction
translates the involution into an edge set, uses hereditary uniqueness on
each closed subset, and applies the canonical Kotzig theorem.

For the lift, Lean uses distinct edge identities and a certificate consisting
of a bridge test for every retained edge and threshold spanning for every
input edge. Subdivision keeps the stronger half and transfers the old
decision to the weaker half, with the orientation fixed in a tie.
Restoring a pendant edge always keeps it. These operations compose,
preserve the certificate, reflect selected losses exactly and preserve
threshold paths on the original vertices. At a join on a common vertex
set, a parent forest passing the bridge test and spanning the retained
child edges at their scores also spans every original child edge at
its score. The inverse recovers the original
decisions given the reduction history. The separate finite-set development
constructs a deterministic reduction trace and bounds its final size.
For checks by revision see [the PR verification record](../../../VERIFY-197.md).

### Numbered join and signed output (PARTIAL)

The numbered program and its postorder evaluation passed a fresh
build, axiom checks and kernel replay through
[URMPostorderTreewidth](URMPostorderTreewidth.lean). The
[verification record](../../../VERIFY-197.md) specifies the 247
local modules in scope. This includes the optimum, the graph
histogram and two input formats. The later [separator packet theorem](URMForestHistogram.lean)
uses the same graph specification. Its fresh build also covers
[conditioned counts](URMRadixIndex.lean) and [value circuits](URMForestWires.lean).
The full dossier and the overall bit bound remain partial.

* `URMCanonical` minimizes over all numbered presentations with the same
  key and dimensions. Its join sums a function of the outputs over the
  compatible codes. Equal child keys give equal sums by construction.
* `URMJoinCells` shares only the active bag pins. It checks activity and
  coverage, enumerates codes on those pins and the two occurrence blocks,
  and aligns the full rational lines of both child representatives.
  `URMRescale` transports the scan, contraction log and matching conditions.
* `URMRowJoin` reads the two endpoint lists and constructs the tagged
  union for one code. `URMTransition` tests loss on the live occurrences.
  `URMOutput` reads back the contracted endpoints, packs a numbered row
  and computes the sign from distinct lost values.
* `URMJoinForest` separately compares the compressed verdict with every
  full run given two safe child forests, containment and bag separation.
  The local numbered comparison takes explicit incidence and score
  agreement after alignment. The recursive construction below supplies both.
* `URMOracle`, `URMIndex` and `URMBestOracle` give an exponential subset
  reference for ranking and unranking, including signed optima under
  original required and allowed masks. The complexity bound for the
  forest counting program remains outside this argument.

Run `python3 -B urm-transition-audit.py` for the small Python comparison
of join codes, signed outputs and conditioned indices. The audit includes
synthetic rows and makes no claim that every row is reachable.

### Fixed slots and complete instruction trees (PARTIAL)

For a supplied valid width-$t$ nice decomposition `td`, the numbered
recurrence starts at `Program.solve X (Program.instructions a t td)`. The input
`a` consists of required edges, allowed edges and a signed objective.
Requirements must be graph edges. Use the indeterminate of the integer
polynomial ring for `X` to compute the signed histogram at the best
weight, setting weights to zero for the unfiltered version.

The coordinator's bakkie run `verify-20261227a` at `4373faf21719`
failed with `sorryAx` in `Program.enumeration` and `Program.solve_spec`.
The [revised source](URMProgram.lean) first proves the sorted
list properties for a general linear order, then supplies the
array order on codes. A computable equality instance compares
the two dimensions and uses the existing order on rows of equal
shape. Collection and the root probe share it. Both original
queries remain. The driver also requests the dependencies of
the sorting lemma, the equality instance and the two definitions
`Program.enumerate` and `Program.solve` separately.
The next bakkie batch `verify-20261228a` at `ab15343643e6`
exited 1. The preserved log identifies the first error at
`URMProgram.lean:62`. Instance search failed to produce
`Std.Total` for the order on the attached function-valued
codes. At line 77 the generic sort theorem no longer matched
the failed definition. That run reported `sorryAx` on all four queries
`enumerate`, `enumeration`, `solve` and `solve_spec`. The
[program](URMProgram.lean) was unchanged at `686b8e345ff8`.
The current source defines `keyedAttach` for any type with
an injective list key. The executable comparison uses only
the two lists. It supplies the decision, transitivity, antisymmetry
and totality directly to the sort. The proof identifies this
comparison with the lifted order and gives strict increase,
coverage, uniqueness and length before specializing to codes.
The key lists the padded array entries
in slot and occurrence order. Every occurrence has a preimage,
so even a layout with repetitions separates distinct codes.
`enumerate` takes the key directly and `enumeration` uses
its agreement with the lifted order. The [screen](URMCodeSweep.lean) and [stack](URMCodeStack.lean)
use `enumerate_ordered` to recover the sorted list under `codeOrder`.
Insert and join both depend on this enumeration, so an
unexpected dependency can travel through the compiled plan
to both solver queries.

The [readout lemma](URMReadout.lean) now takes any list of
keyed values. It no longer needs a plan. The solver passes the
same state equality decision to the table and probe. The proof
`solve_histories` uses [table_exact](URMRecurrence.lean) to
replace the table by all histories. Then `solve_spec` applies
the list lemma. The [program](URMProgram.lean) checks the
four kernel declarations synchronously and reports immediate
references carrying each unexpected dependency.
[URMReachable](URMReachable.lean) repeats the checks on import.
The [log checker](urm-repair-log.py) with `--program` requires
35 reports, including the list lemma and table identity, plus the import check.
Use `python3 -B urm-repair-log.py --through URMReachable LOG`
to require every axiom report in its local import dependencies
as well. The fresh bakkie build at `c1b1b1583aa9` passed on
30 December. All 261 queries in the 40 dossier modules through
`URMReachable` reported only standard axioms or none. The import
check passed. In particular, the four Program dependencies are
clear. The [receipt](../../../VERIFY-197.md) specifies the scope
of this check. The generator and indexing modules require
separate checks.

The [finite comparison](urm-program-audit.py) checked the padded
list order against independent enumeration by first occurrence
on 803 layouts, including 685 with repeats. All 3,212 filtered
lists agreed. A separate readout check compared signed tables
with full histories for 74,529 synthetic integer plans. Neither
check establishes the dependencies of a Lean declaration.

[URMSchedule](URMSchedule.lean) translates the canonical
`URMTreewidth.NiceTD` into [URMProgram](URMProgram.lean) with $b=t+1$
slots. On descent through a forget, give the returning vertex the
least vacant slot. Keep the current function on every other descent,
including both join arcs. The proof derives injectivity on every bag,
preservation of the node count and an exact sum of any natural cost
of the two mask flags and objective over introduced edges. Finding
and normalizing a general decomposition are separate tasks.

* [URMIntroduce](URMIntroduce.lean) adds one rank pin to the live pins.
  [URMForget](URMForget.lean) moves an old slot to a fresh private
  vertex before recompression. The old rank is exposed for projection.
  [URMEdge](URMEdge.lean) scans active edges even if selection is banned.
* [URMReachable](URMReachable.lean) propagates acyclicity, canonical
  form, isolation of unused slots and both size bounds. Its
  `forget_reachable` needs only the coverage test on an active slot.
* [URMSlotRead](URMSlotRead.lean) and [URMContributions](URMContributions.lean)
  recover the bag bits and unit signs after compression, resizing and
  canonicalization. [URMCoverage](URMCoverage.lean) relates the covered
  slots to the saturated bag vertices. The join test and bag separation
  then imply disjoint saturated vertex sets in the two children.
* [URMSelection](URMSelection.lean) and [URMHistory](URMHistory.lean)
  project every history to a matching on introduced edges with exactly
  its objective, cardinality exponent and coverage. A present root
  weight is attained by a matching satisfying the masks. The
  terminal comparison below supplies unique restriction and
  completeness.
* [URMEmptyScan](URMEmptyScan.lean) and [URMActivity](URMActivity.lean)
  track the other bag vector. Only slots in the current bag can be
  active. At an empty bag both compressed dimensions vanish and the
  decoded row ignores the padding. The theorem `solve_all` thus reads
  the maximum and mass over **all** surviving positions.
* [URMObstruction](URMObstruction.lean), [URMGraphPaths](URMGraphPaths.lean)
  and [URMGraphSafety](URMGraphSafety.lean) compare survival of selected
  score classes to the canonical rational certificate on unordered graph
  edges. For a fixed matching and agreeing ranks, an avoiding path at
  the selected score is exactly a threshold path after deleting that
  edge. All active-induced edges participate, whatever the selection mask.
* [URMSubtreeWitness](URMSubtreeWitness.lean) descends a global certificate
  to full witnesses on every original piece. A forgotten active vertex
  has its partner edge inside by the outside-edge boundary condition.
  Conversely the root piece recovers the certificate. This argument
  uses the same matching and ranks throughout.
* [URMNumberedSafe](URMNumberedSafe.lean) compares the actual edge and
  join tests to full greedy runs given the safe child traces, live
  numberings, padded vertex injection and aligned scores.
* [URMRunTransport](URMRunTransport.lean) and [URMTagRun](URMTagRun.lean)
  carry the actual decisions of a scan through changes of names.
  [URMInflateRun](URMInflateRun.lean) and [URMInflateJoin](URMInflateJoin.lean)
  reopen a trace and extend the input to include the old rejects.
  An original child occurrence survives precisely if it was in the
  child forest and, whenever exposed in the summary, the scan kept it.
  At a join the right trace opens first against the left summary.
  The left trace then opens against the entire right input.
* [URMPartialNames](URMPartialNames.lean), [URMNumberedLift](URMNumberedLift.lean)
  and [URMOriginalLift](URMOriginalLift.lean) apply this rule to a
  numbered scan on a valid decomposition. A child supplies a safe
  original forest, its trace and a correspondence to the row.
  [URMDecoders](URMDecoders.lean) and [URMSourceSlots](URMSourceSlots.lean)
  invert the scheduled slots on the active bag and separate the private
  blocks. Unused padding has its own summand, even for an empty graph.
  [URMRowNames](URMRowNames.lean), [URMJoinView](URMJoinView.lean)
  and [URMEdgeView](URMEdgeView.lean) assemble the maps from separate
  child enumerations respecting incidence, with scores aligned on the
  exposed scale. The active edge case also checks the matching guard.
  The fixed-lift comparison below follows this same parent run
  through recompression on original names. The terminal argument
  for optimization and counting is independent of the comparison.
* [URMRecurrence](URMRecurrence.lean) and [URMReadout](URMReadout.lean)
  compare the aggregated table with every numbered branch history.
  The [signed report](SIGNED-COUNTING.md) distinguishes this algebraic
  identity from the comparison with labelled endpoint orders.
* [URMRootReduction](URMRootReduction.lean) gives a conditional readout
  for signed integer histograms with graph-edge requirements. The
  terminal argument supplies `Witnessed`. The position
  comparison below supplies `Balanced`, equality with the full
  endpoint sum at every score. See [the signed report](SIGNED-COUNTING.md) for the
  reference identity, including masks.
* [URMPinTransport](URMPinTransport.lean), [URMSurvivors](URMSurvivors.lean)
  and [URMInsertRanks](URMInsertRanks.lean) track distinct live values
  across canonical keys, insertion and scans. [URMProfileProgram](URMProfileProgram.lean)
  expands each numbered history into a list of visibility profiles,
  keeping all levels and multiplicities. The proof recovers its
  signed term from these lists. [URMCensusSolver](URMCensusSolver.lean)
  reduces both root conditions to one unsigned multiset comparison
  by weight, selection count and number of levels. The expansion
  is a proof reference and can have exponentially many positions.
* [URMPartition](URMPartition.lean) partitions the full expansion
  by masked graph matching, preserving repeated positions.
  [URMGuided](URMGuided.lean) prescribes all introductions by that
  matching. [URMGuidedSolver](URMGuidedSolver.lean) reduces the general
  comparison in both directions to profile lengths versus full order
  lengths for one matching at zero objective. The [signed report](SIGNED-COUNTING.md)
  gives the quantifiers and the proof.
* [URMSize](URMSize.lean) bounds stored keys by $S=(4b+2)^{15b+2}$.
  [URMVisits](URMVisits.lean) charges at most $DS^2(1+(7b+2)^{7b+1})$
  raw candidate visits over $D$ nodes. This excludes the cost of
  processing a candidate, including canonicalization and bit operations.
* [URMHistorySize](URMHistorySize.lean), [URMArithmetic](URMArithmetic.lean)
  and [URMBitBounds](URMBitBounds.lean) bound the number of histories,
  the degrees and magnitudes in each stored bucket and partial sums of
  coefficient products at joins. The signed report gives the formulas.
* [URMCollectionCost](URMCollectionCost.lean) and [URMSearchCost](URMSearchCost.lean)
  count actual list key comparisons and budget one exhaustive cut
  search per attempt and one full canonical search per emission.
  With $C=1+(7b+2)^{7b+1}$ the total trial budget is
  $DS^2C((7b+1)2^{7b+1}+(4b+2)^{21b}+S)$. This leaves the costs of
  enumeration and individual predicates open. [URMTermBudget](URMTermBudget.lean)
  and [URMPartialBuckets](URMPartialBuckets.lean) cover raw
  polynomial products and every intermediate collection bucket.
* [URMStorage](URMStorage.lean) bounds the weight magnitude, degree
  and coefficient magnitude of raw and partially collected rows.
  [URMValueCalls](URMValueCalls.lean) counts value products and
  competitions under supplied prices. The [signed report](SIGNED-COUNTING.md)
  gives the bounded arithmetic alternative and the combined work
  count. The binary evaluator below starts with a compiled program.
  The bit cost of compiling it is open in Lean.

### Postorder evaluation and collection

For the numbered polynomial recurrence, the [script](URMTableOrder.lean)
evaluates the child of larger Strahler rank first. At equal ranks
it evaluates the left child first. An [instruction](URMTableRun.lean)
restores the left and right arguments before the nested binds, so
the ordered output list agrees with the ordinary table.

The [bit interpreter](URMPostorderRead.lean) reads the operand
frames from the stack. [Each transfer](URMPostorderTape.lean)
costs two units per bit. For $D$ nodes, $L$ leaves and $F$ bits per
frame, the file needs at most $(1+\lfloor\log_2 L\rfloor)F$ cells.
The [root frame](URMPostorderPeak.lean) is still present after
$2(2D-1)F$ transfer units. The [scheduled version](URMPostorderSchedule.lean)
drains it for another $2F$. See the [proof map](../../../lean/docs/general-urm-treewidth.md)
for the scope of the [encoding](URMPostorderRecords.lean) and the
[signed report](SIGNED-COUNTING.md) for its width. The bound applies
to this table file.

Two [scratch files](URMPostorderScratch.lean) hold raw rows and
the current collection. With $P$ bits per row and $A=S^2C$
raw positions, the [combined run](URMPostorderFiles.lean) uses
at most $AP+(2+\lfloor\log_2 D\rfloor)F$ cells and charges at most
$4D(AP+(A+2)F)$ transfer units, including the root read.
The bound leaves conversion costs, decoded working storage,
the local computations and the global peak open. The next evaluator
uses fixed fields and its own accounting for padded arrays.

The [finite audit](urm-table-order-audit.py) compared 9,306 orders
across all 1,374 shapes through ten nodes. It found 702 improvements
over left-first evaluation and no disagreement with the optimum.
On a separate right comb with 192 joins the peak dropped from
193 to two frames. Of 3,528 right-first joins in the small runs,
swapping the operands would have changed 2,586 result lists.
The three-file replay checked 241,008 partial collections across
5,502 runs. In 23,813 instructions the completed stack retained
saved tables throughout the update.

### Postorder evaluation with shared branch tables

[scheduled_budget](URMPostorderAdvice.lean) gives a single library
and root address for every tree with the specified dimensions.
The command tape contains one instruction per node. A
[template](URMPostorderTemplates.lean) records each choice of local
slots and masks. At an edge the low bit of a template score selects
the branches that receive the actual weight. The
[dispatcher](URMPostorderDispatch.lean) creates one bank at a time.
A change of weights and masks preserves the arities and join order.

[Expansion](URMPostorderIssue.lean) visits all padded operand
positions. [Collection](URMPostorderCollect.lean) sends every raw
position through all table slots. Both operations preserve the
ordered recurrence after erasing vacancies. The [probe](URMPostorderProbe.lean)
returns the exact score and coefficients, with a separate presence
bit. The [machine](URMPostorderMachine.lean) counts the operand stack,
raw positions, output frame and current gate outputs simultaneously.
The [shared bound](URMPostorderSolver.lean) also includes the library,
root address, whole command tape, dispatch gates and current bank.

For $D$ nodes and $u$ score magnitude bits, the sum of annotated
gates, transfer units and peak bits is at most
$2^{40(2J+H+4)}(D+u+2)^{40}$. The [signed report](SIGNED-COUNTING.md)
defines $J,H$ and gives the individual terms. This bound starts
with the compiled inputs and fixed routing.

The [finite audit](urm-postorder-bank-audit.py) checked 803 synthetic
plans, 48,492 padded emissions and 145,476 insertion cells. Of
3,212 probes, 34 gave present all-zero arrays.

### Constructing the program from the graph file (PARTIAL)

[generated_solver](URMPostorderGenerate.lean) starts with a valid
nice decomposition on fixed-width vertex names and a magnitude
bound on edge weights. It gives a source with one record per
introduced edge. For each unordered pair the encoder writes the
smaller endpoint first. The [reader](URMPostorderSource.lean)
accepts a prefix and preserves the remaining bits. The semantics
also cover arbitrary record order, reversed endpoints and agreeing
duplicates.

* The [address arithmetic](URMPostorderRadix.lean) and
  [cut test](URMPostorderBook.lean) implement the address book.
  Decoding the address of any good key gives back that key.
  The [factory](URMPostorderFactory.lean) caches decoded keys and
  evaluates integer branch lists to build the whole shared library.
* The [plan](URMPostorderPlan.lean) passes slot assignments down the
  tree and ranks back up. It needs one visit per node. Each edge is
  referenced once. The [router](URMPostorderRoute.lean) tests both
  endpoint orders and fills in the mask bits and signed price.
* [cold](URMPostorderCold.lean) takes only bits. It assembles the
  program, reads it back, runs it and writes the reply.
  [uniform_solver](URMPostorderUniform.lean) identifies that reply
  with the exact optimum and signed coefficients over **all**
  surviving histories. If the requirements are graph edges, a
  present optimum has a matching witness respecting both masks.

The [bound](URMPostorderCharges.lean) adds search trials, plan
visits, annotated gates, transfer units and selected peak bits.
It includes the source, program copies, routing outputs, reply
and evaluator workspace. It leaves open the bit cost of search,
parsing, slot assignment and wiring, and the temporary space used
to build the program. [cold_histogram](URMPostorderHistogram.lean)
identifies the signed reply with the graph histogram under the
graph-edge requirement.

### A graph file without a decomposition

[Packet.encode_exact](URMPostorderPacket.lean) encodes each edge
once in either orientation. The file specifies vertex and score
widths and the edge count. It supplies no decomposition. The
[scan](URMPostorderScan.lean) retains each vertex from its first
edge to its last. At each record its bag contains the two endpoints
and every vertex seen both strictly earlier and strictly later.
The resulting [path](URMPostorderFrontier.lean) has empty root and
leaf. There are exactly $1+m+2v$ nodes for $m$ edges and $v$
incident vertices, and the postorder rank is zero.
[path_iff](URMPostorderPath.lean) characterizes the least join-free
width by minimization over edge orders. The program uses the given
order. Even the same four-edge path can give width one or two.

The [graph driver](URMPostorderGraph.lean) expands a compact library
of unit templates. A [second version](URMPostorderCarry.lean)
maintains [one slot per bag position](URMPostorderPins.lean) with
an occupancy bit and vertex word. Moving from the root to the leaf
it fills the least vacancy at a forget and clears the named slot at
an introduction. [roll_eq](URMPostorderRoll.lean) proves the emitted
sockets agree with the original plan. Both drivers give infeasibility
or the optimum and exact counts by size, under correct input fields,
sufficient width and graph-edge requirements.

A third [graph driver](URMPostorderTreewidth.lean) finds an optimal
decomposition by exhaustive search. [Bags.best_width](URMPostorderBags.lean)
identifies the minimum with ordinary treewidth, including isolated
vertices. A [fold](URMPostorderFold.lean) visits binary groupings
of oriented edges. Its [comparison files](URMPostorderFoldBudget.lean)
together use at most three graph-file lengths. With $m$ records,
the selected [nice decomposition](URMPostorderShapeSize.lean) has
at most $1+5m+\max(m-1,0)(t+3)$ nodes at treewidth $t$.

The [job stack](URMPostorderStack.lean) holds the waiting subtrees
and slot tables. The [bit sweeps](URMPostorderShuttleJobs.lean)
rewrite the leading table using $b(4p+6)$ instructions per access
for $b=t+1$ slots and $p$-bit names. The [prefix counts](URMPostorderShuttleTrace.lean)
recover the sweep count from the job file. The [storage estimate](URMPostorderRetained.lean)
allows retaining a job boundary while expanding the library and
running a slot access. The [signed report](SIGNED-COUNTING.md)
gives the combined charges and their limits for that implementation.

The [finite audit](urm-shape-audit.py) independently minimizes
over ordered edge splits, using a table indexed by edge subsets.
It checks the candidate count against the Catalan formula and
the width against the minimum over all vertex elimination orders
for all 1,024 labelled graphs on five vertices. Run `python3 -B urm-shape-audit.py`
from this directory.

For a log from this build, `python3 -B urm-repair-log.py --through URMPostorderTreewidth LOG`
checks all 1,381 dossier axiom reports. See the [proof map](../../../lean/docs/general-urm-treewidth.md)
for the dependency chain and the [receipt](../../../VERIFY-197.md)
for compilation, kernel replay and the imported axiom check.

### Direct graph algorithm (PARTIAL)

The [separator construction](SEPARATORS.md) assigns records to bags
of size at most $4(t+1)+1$ and produces a binary shape for the nice
builder. It needs only the incident vertices. The [direct evaluation](SIGNED-COUNTING.md#direct-bit-algorithm-and-checked-controller)
processes a proposal as soon as its index is offered. Pages 38–41 of
the [paper](../../../preprints/general-urm-treewidth/paper.pdf#page=38)
give the written bit-time and global storage argument.

The separate [218-module check](urm-bit-pass-check.sh) starts with
the [packet reader and column tapes](URMPostorderGraphSetup.lean).
It verifies a [restoring adjacency query](URMPostorderGraphAdjacency.lean)
for the [separator search](URMPostorderGrouping.lean).
[Graph.planned](URMPostorderGraphPlan.lean) produces a numbered tree
from packet bits with no supplied decomposition. At width $w\le4(t+1)$
its script has at most $(2m+1)(3(w+1)+2)$ commands. The [postorder proof](URMPostorderGraphScript.lean)
checks operand order over any saved stack. [First-hit insertion](URMPostorderGraphCollect.lean)
bounds table lengths, including after a zero result.

The [physical prefix](URMPostorderGraphIndex.lean) now constructs
the incident list in search order. On simple packets the [root proof](URMPostorderGraphSimple.lean)
checks unordered edge coverage, payload retrieval and disjoint joins.
[Recomputing every slot](URMPostorderGraphReslot.lean) by restoring
the least vacancy on descent gives the same numbered tree.
The [query pass](URMPostorderGraphQuery.lean) produces the directed
query word from two names held in dictionary format, runs the probe
and restores both registers in exactly $2p+m(3p+4)+6$ steps and at
most $m+6p+2mp+7$ bits; its answer is the adapter of the search.
The [cursor](URMPostorderGraphCursor.lean) moves the top name of a
dictionary-format tape onto another in exactly $2p+2$ steps with the
start as the peak; it loads a register from the dictionary and stores
it back, and a source shorter than the clock stalls.
The [sweep](URMPostorderGraphSweep.lean) enumerates two
dictionary-format tapes pair by pair. The left dictionary is consumed
once, each name being loaded into the left register and parked; for
every left name the right dictionary is consumed onto a parked tape,
each name being taken into the right register, asked by the query pass
and parked, and the right names are then returned before the next row;
finally the left dictionary is recalled. A clock of $p$ marks is never
consumed: popped symbols park a mark and pushed symbols return it.
Name counts are unary marks carried by the name in flight, so
zero-bit names are enumerated too. Every move conserves storage and
takes $2p+2$ steps. The sweep takes exactly
$d(d'(8p+m(3p+4)+12)+6p+8)+2$ steps and at most
$m+2mp+5+p+(d+d')(2p+1)+4+dd'$ bits at every prefix, the halt being
the peak, and its answer stack is the reversed row-major table of the
directed occurrence predicate. A source shorter than its count stalls
in the move. The [matrix pass](URMPostorderGraphMatrix.lean) reads
the enumerated pairs in the order the separator search reads them.
`VertexCut.links` keeps an arc from $x$ to $y$ when either orientation
is an edge, and `Build.search_congr` proves that two oracles with the
same symmetric closure give the same trial count, guess and tree; the
search therefore reads the directed table only through its closure.
The aligned transpose of that table is the sweep of the packet with
the two names of every record exchanged, whose pair probe is the same
two endpoint columns paired the other way, so the second sweep costs
the same as the first on the restored dictionaries. The pass pops both
answer stacks in lockstep and keeps the disjunction in exactly $dd'+1$
steps and at most $2dd'+1$ bits at every prefix, the start being the
peak; its output is the symmetrized table in row-major order, the
order in which `links` visits the pairs, and `sym_mem` identifies each
entry with the membership question that `links` asks. Unequal stacks
stall.

The [link writer](URMPostorderGraphLinks.lean) consumes that table
and restores both dictionaries. With $h$ hits the exact charge is
$d(d'(6p+7)+6p+8)+2+(4p+8)h$ steps. The initial storage plus
$(4p+8)h$ bits covers every prefix. Each hit writes the output node
above the input node. For a dictionary paired with itself the
result determines the entire list of links, last arc on top.
The [copy pass](URMPostorderGraphCopies.lean) turns one arc at a time
and writes $r+1$ parallel copies. Given unary clocks, the reversed
protected terminal arcs and the reversed free bridges, three runs
write the complete split network in list order.

The [terminal controller](URMPostorderGraphTerminals.lean) starts
with $q$ unary marks and explores the three choices per terminal.
Each trial returns one bit. The number $c$ of trials and the first
successful result agree with the list search. The controller uses
at most $3c+q-2$ steps and $2q+2$ bits. On failure it restores all
marks after exactly $3^q$ trials. The [online size tests](URMPostorderGraphLimits.lean)
maintain unused and excess marks for each choice during the same
transitions. Assume both lists have no repetitions and all terminals
belong to the vertex list. Only trials within all three limits need
a cut reply. The combined bound is $5k+3q+2$ bits given unary
allowances.

For a terminal prefix the [survivor pass](URMPostorderGraphSurvivors.lean)
turns the dictionary and assigns each name one of four roles. It
restores the dictionary and the choices. The [bridge passes](URMPostorderGraphBridges.lean)
supply both missing arc stacks, the clock widths and the source and sink.
The [residual search](URMPostorderGraphCut.lean) takes the first
crossing and records one parent arc per discovery. Reading this stack
backwards and reversing the selected path in forward order gives the
same ordered residual as the functional table. The [cut reply](URMPostorderGraphReply.lean)
agrees with the guarded client on this input. On success the
[recovery pass](URMPostorderGraphRecover.lean) reads the reached words
and free flags, restores both word tapes and supplies the deletion and
side columns. The [storage proof](URMPostorderGraphSpace.lean) bounds
the data at each step including the reserve for saved tapes.
[Initialization](URMPostorderGraphAllowances.lean) restores the guess
and vertex count while loading the positions and allowances. The
[controller](URMPostorderGraphClient.lean) pauses at admissible trials.
Its contract takes a prepared network and uses the actual residual
halt. The [first successful answer](URMPostorderGraphAnswer.lean)
combines the initial deletions with the recovered columns.

The [integrated schedule](URMPostorderGraphSchedule.lean) builds the
network afresh at each admissible assignment. The [trial](URMPostorderGraphAttempt.lean)
pays for [preparation](URMPostorderGraphPreparation.lean), the search
and [scratch cleanup](URMPostorderGraphScratch.lean) before returning the
original graph, dictionary, assignment and allowance. The [whole call](URMPostorderGraphSeparate.lean)
includes initialization, recovery and [final cleanup](URMPostorderGraphReset.lean).
The [root call](URMPostorderGraphFirst.lean) starts from the packet
and a suffix. It builds the dictionary and tries guess one. On success
the two counted files and bits determine the parent bag and both ordered
child problems. The [child writer](URMPostorderGraphChildren.lean)
uses the terminal count less the initial deletions to find the surviving
boundary. It writes three complete dictionaries and all nine counts.
The [agenda](URMPostorderGraphAgenda.lean) parks right children while
visiting left ones. The [traversal](URMPostorderGraphGrow.lean)
returns a failure bit and restores the waiting stack. The
[packet machine](URMPostorderGraphPlanner.lean) retries until the
first successful guess and retains its reversed preorder of bags.
The [decoder](URMPostorderGraphUnpack.lean) recovers the numbered
plan by list operations on those frames and the preserved columns.

The [next machine](URMPostorderGraphAllocate.lean) consumes the frames,
releases the saved root and guess, and restores all five columns.
It writes one bit per occurrence per bag. The first covering bag in
preorder gets the record, including its original orientation and
payload. The [output interpretation](URMPostorderGraphOwners.lean)
recovers the exact trimmed tree and numbered plan. See the
[post-search costs](SEPARATORS.md#from-bags-to-record-positions).

The [independent audit](urm-residual-audit.py) compares minimum cuts, returned bits and
step counts on directed multigraphs. [The separator report](SEPARATORS.md) gives the costs.

The [serial pass](URMPostorderGraphSerial.lean) turns the preorder
file of the numbered tree into the reverse script. A leaf costs four steps,
a unary command twice its word length plus four and a join eight;
the output tape is the reversed script and the unary header fills the
slot count. The [clock passes](URMPostorderGraphClocks.lean) then
clear the reader, turn the reverse script and build both clocks from
the unary slot count and script alone. [Clocks.produce](URMPostorderGraphClocks.lean)
charges the serial pass at $3N+s+2C+2b+X+30$ bits with no planner step.

[Trimmed.pass](URMPostorderGraphTrimmed.lean) consumes the masks
and writes the forks and unary leaf addresses. These permute the
entire index interval. [Dereferencing them](URMPostorderGraphAddresses.lean)
recovers the ordered grouping, including identical records.
The [stack audit](urm-address-audit.py) checks every address,
join and step count on the graph fixtures and synthetic masks.
It also tests inherited slots interleaved with fresh requests.

[Pages 41–62](../../../preprints/general-urm-treewidth/paper.pdf#page=41)
give the bounds. [Local slot allocation](URMPostorderGraphOccupy.lean)
starts with unary requests and a slot count. [Writing the numbered
preorder](URMPostorderGraphWrite.lean) starts with five field stacks
and two unary widths. The [traversal](URMPostorderGraphRouted.lean)
supplies those inputs from the trimmed file and restored columns.
At a fork the child tests exterior membership against the parent
junction. [Two list sweeps](URMPostorderGraphFringeWalk.lean) compute the width and generate
the tag and slot stacks. [The payload pass](URMPostorderGraphGathered.lean) reads each mask
and score by record position with explicit stack costs.

[Both row readers](URMPostorderGraphAttend.lean) now run at each offer. The [handler](URMPostorderGraphDispatch.lean)
and [service invariant](URMPostorderGraphSession.lean) link the last offer of each command
to the physical close, even on a miss. [PacketReply.run](URMPostorderGraphPacketReply.lean)
starts from packet bits and a suffix for given fixed-width local rules.
It ends with a flag and the payload at the zero key, using zero padding
on a miss. [Ordinal.run](URMPostorderGraphOrdinal.lean) obtains the rules by indexing bounded
typed branch lists with decodable rows. The [proof map](../../../lean/docs/general-urm-treewidth.md#from-the-packet-to-a-fixed-width-answer)
distinguishes the stack passes from the remaining list operations.
The [directory selector](URMPostorderGraphSelector.lean) and
[junction pass](URMPostorderGraphJunction.lean) now have local tape bounds.
The [width-independent controller](URMPostorderGraphResponse.lean)
builds and clears the gate clocks, parses the command and performs
[first-hit insertion](URMPostorderGraphSplice.lean) on framed rows.
The proposal and competition calls still exclude internal costs.

[Degree.root](URMPostorderGraphDegree.lean) verifies the signed sum,
masks and matching guards for a fixed choice. A [single program](URMPostorderGraphDecision.lean)
decides ordinary matching feasibility on all packets. Two opposite
required edges of a four-cycle pass this test. The other two edges
form a different perfect matching on the same endpoints, even if
the masks forbid taking them. [Rival.certificate](URMPostorderGraphRival.lean)
tests two supplied choices at drops. An [exhaustive reference](URMPostorderGraphReference.lean)
takes the largest signed score among candidates with no distinct
equal-degree competitor. It enumerates all subfiles for both roles.

The [alternative recurrence](URMPostorderGraphStrategy.lean) instead
collects all possible rival loads with a bit for agreement on the
records already processed. The rivals may violate either mask.
Only candidates contribute to the objective. At the root a second
matching on the same endpoints leaves a false agreement bit.
[The maximum at the initial key](URMPostorderGraphOptimal.lean) agrees
with the reference on loopless files with distinct unordered keys,
even when negative. Its absence means infeasibility. This proof
uses the record definition of unique restriction.

For $b$ slots the [ordered packed tables](URMPostorderGraphExactRows.lean)
use $b+2^b$ bits per key. [Restoring the agreeing entry](URMPostorderGraphCompact.lean)
from the candidate leaves one bit per possible disagreeing load.
[Both packet evaluators](URMPostorderGraphSignedPlan.lean) work at
all widths. The [controller field](URMPostorderGraphCompactBounds.lean)
fits through nine slots. Its writer uses [explicit pending jobs](URMPostorderGraphPending.lean).
The [signed controller](URMPostorderGraphFinePacket.lean) measures
the sign position and compares at the first hit on the actual tape.
The [ripple controller](URMPostorderGraphRipplePacket.lean) also
splits and adds the two score words at each occupied position of
the padded grid. It skips addition at a miss and restores the suffix.

A [batch lookup](URMPostorderGraphBatchFlags.lean) forms the edit flags
from supplied name tapes and passes them to the slot scanner. It also
normalizes proposed rival lists. The [operation bounds](SEPARATORS.md#pending-jobs-and-signed-tables)
include [a sum over actual offers](URMPostorderGraphOfferBudget.lean)
for normalization, signed addition and comparison. The rival table
bound is doubly exponential in $b$. Constructing the operands and
normalizing the rival list still use a single call in the controller.

The separate [numbered forest representation](URMPostorderGraphForestKey.lean)
fits at every slot count. It retains both endpoint coordinates and
all ranks. [Rank enumeration](URMPostorderGraphForestPins.lean) visits
each assignment once in radix order. [ForestTrial.run](URMPostorderGraphForestTrial.lean)
executes supplied bounded lists with modular addition and signed
comparison. A [Mathlib proof](URMForestPacket.lean) identifies these
fields with [finite rows](URMRows.lean). On numbered pins the two
visible comparison tests retain exactly the [refinement set](URMCells.lean),
without duplicate codes. Outputs of a supplied function occur in radix
order and correspond to rational witnesses.

The [concrete rules](URMForestOrdered.lean) use the numbered program's
comparison order for introductions and joins. They also handle the
leaf, forget and masked edge cases. [Table equality](URMForestTables.lean)
includes proposal order and bounds the signed scores before collection.
For simple files the [separator script](URMForestSchedule.lean) is the
numbered schedule on a [valid nice decomposition](URMForestGraph.lean).
[Ordered.execute](URMForestReadout.lean) returns the optional score of
that program at every slot count. Its time bound charges a single call
for each local proposal. Routing job data and charging the forest scan
and canonicalization inside that call remain open.

[Ordered.Ripple.run](URMForestRipple.lean) uses the actual summands
and measured insertion at all widths. [The added cost](URMForestBudget.lean)
covers every padded position, including misses. For counting, the
[ring version](URMForestMass.lean) keeps a signed objective and
a [packed residue](URMForestResidue.lean) in the same field budget.
The [controller](URMForestExecute.lean) and [list evaluator](URMForestDirect.lean)
return the same answer with arbitrary suffixes. The [digits](URMForestDigits.lean)
recover all integer coefficients. [Residue.end_to_end](URMForestHistogram.lean)
identifies absence with infeasibility and each digit with the number
of optimal uniquely restricted matchings of that size. Its arithmetic
is charged by calls. A [separate circuit count](URMForestWires.lean)
applies to the values in the emitted numbered program.

The [slot audit](urm-routed-audit.py) decodes the emitted script,
uses live slot numbers to run signed tables and checks the optimum
and size histogram by enumerating matchings on the original names.
This tests the layout and signed semantics independently of the
generic Lean service.

The [packet audit](urm-column-audit.py) checks signed fields,
orientations, masks and suffixes on 1,041 packets. It measures widths,
replays 35,758 instructions and independently prices the dictionary,
clock passes and local closes with synthetic completed tables. It
derives the serial pass cost and reverse script tape from the replayed
instructions and compares both with the Lean run on every packet. It
prices every ordered pair among the first three dictionary names
through the physical query pass and compares the answer bits. It
prices taking those names onto a register stack and giving them back.
It prices the whole sweep on those names from the record count and
name width alone and compares the row-major answer bits. It prices
the second sweep on the transposed view and the matrix pass on those
names at $dd'+1$ steps and compares the symmetrized bits. It derives
the links step count and both bits of every output cell directly from
the packet. The [corruption check](urm-column-corrupt.py) tests
altered charges, damaged answer bits, truncated receipts and changes
to tags, endpoint order and arc order, including a spurious arc on an
empty output.

The [driver](urm-bit-pass-check.sh) writes Lean trees and groupings
to `groups.jsonl` in its output directory. Pass that file to
[urm-group-audit.py](urm-group-audit.py) to check the bags and widths
and replay the signed tables on all 1,024 five-vertex graphs and five
sparse-label inputs. On the same cases, the driver runs the
post-search machine on frames encoded from the list search. Its
[ownership audit](urm-owner-audit.py) locates the first covering
bag independently for each occurrence and compares every physical
symbol, exact time, file volume and interpreted shape. It also
tests changes to every output symbol and seven other corruptions
per case. See the [receipt](../../../VERIFY-197.md) for commands.

From this directory run the following independent checks. The first
compares bag and grouping widths with elimination on every six-vertex
graph. The second compares the signed tables with literal matching
buckets on 394 packets, including contradictory masks and sparse names.

~~~sh
python3 -B urm-separator-audit.py
python3 -B urm-packet-histogram-audit.py
~~~

### Optimum weight via terminal cuts

[URMCutOptimum](URMCutOptimum.lean) proves
`Program.solve_optimal` for the numbered evaluator on a supplied
valid nice decomposition with required edges in the graph.
The score is attained and maximal whenever the answer is present.
Absence is equivalent to infeasibility. This uses signed integer
weights, any commutative coefficient ring and any value of the
indeterminate. There is no census premise. The histogram uses
the separate argument below.

* [URMCutSafety](URMCutSafety.lean) considers a selected score
  $q=(r,0)$. Require zero Boolean difference across strictly stronger
  edges and prescribe a separate difference on each tied occurrence.
  All assignments are possible exactly if none of the tied edges has
  an avoiding path at threshold $q$. Use the cut after deleting each
  bridge and add the requested unit differences modulo two.
* [URMCutBoundary](URMCutBoundary.lean) identifies terminal colorings
  $C_H(q)$ constant along threshold paths. A fixed feasible request
  gives a translate of this space. All translates together give
  $C_H((r,1))$, the strict-threshold space. In
  [URMCutGlue](URMCutGlue.lean) a union of safe pieces is safe iff
  the sum of the two strict spaces equals the sum of the two weak
  spaces for every $r$. The parent space is the intersection at
  each threshold. Thus safe substitutes need only agree on terminal
  paths. [URMCutUnion](URMCutUnion.lean) and [URMCutBlocks](URMCutBlocks.lean)
  instantiate gluing on original pieces and on the numbered blocks.
* [URMCutRename](URMCutRename.lean), [URMCutPack](URMCutPack.lean) and
  [URMCutScan](URMCutScan.lean) follow the actual greedy scan,
  trace, numbering, resize and canonicalization. On the input rational
  scale, `scan_shows` restores the active bag values, every terminal
  path test and exactly the set of ranks left by that trace.
  Padding does not contribute live pins. The value set is tracked
  separately since connectivity alone need not expose all ranks.
* [URMCutMove](URMCutMove.lean), [URMCutRep](URMCutRep.lean) and
  [URMCutAlign](URMCutAlign.lean) align the decoded pins by increasing
  rational embeddings. These move the hidden ranks as well. The
  invariant `Cut.Rep` records full safety, equality of ranks on
  already introduced matched pairs, active bag ranks and agreement of
  terminal tests. Forgetting a vertex restricts those tests after a
  move to private storage. [URMCutJoin](URMCutJoin.lean) patches
  aligned assignments on the common bag. [URMCutSingle](URMCutSingle.lean)
  and [URMCutEdge](URMCutEdge.lean) add the fresh edge as a separate
  block when active. [URMCutIntro](URMCutIntro.lean) treats each
  new active vertex as isolated at its insertion rank.
* [URMCutSound](URMCutSound.lean) constructs a full realization for
  each guided list member. [URMCutWitness](URMCutWitness.lean) derives
  `forced_pass` and `witnessed` by the matching partition. Conversely,
  [URMCutCodes](URMCutCodes.lean) and [URMCutGuards](URMCutGuards.lean)
  use a prescribed certificate to select rank codes and pass the
  coverage tests. [URMCutFollow](URMCutFollow.lean) and
  [URMCutComplete](URMCutComplete.lean) construct a position on the
  actual branch lists at the given ranks. Thus the forced list is
  nonempty exactly for uniquely restricted matchings. The two proofs
  give no bijection between repeated positions and labelled orders.
* The unchecked [URMCutSource](URMCutSource.lean) draft relates the row to an independent
  compression on original names. The terminal cuts agree for any
  greedy tie choice. The decoded live values contain the active bag
  ranks and are contained in the ranks of active original vertices.
  `Rep.pin_lift` chooses a labelled preimage for every live pin and
  recovers its weak order, allowing repeated labels. The proof does
  not identify the two forests occurrence by occurrence.

### Labelled orders and histogram

[URMLevelSolver](URMLevelSolver.lean) proves
`Program.solve_histogram`. Given the same decomposition and
graph-edge requirements, the coefficient of degree $i$ in a
present answer counts exactly the size-$i$ matchings attaining the
maximum. With zero weights it counts the entire masked family by
size. [URMLevelIndex](URMLevelIndex.lean) uses the numbered table
to implement the exclusion counts in `table_indices`, with or
without a size restriction. The earlier subset oracle is separate.

* [URMLevelOrder](URMLevelOrder.lean), [URMLevelRoute](URMLevelRoute.lean)
  and [URMLevelMix](URMLevelMix.lean) distinguish a full merge
  direction from the visible part of a step. For example a tie
  with a hidden right class contributes a visible left step.
* [URMLevelSame](URMLevelSame.lean) recovers the weak order on all
  original labels from two restrictions and the full directions.
  [URMLevelCodes](URMLevelCodes.lean) shows that the visible word
  identifies at most one code for the given rows.
* [URMLevelBook](URMLevelBook.lean) and [URMLevelChoices](URMLevelChoices.lean)
  keep a separate order for each position. [URMLevelPoints](URMLevelPoints.lean)
  interchanges the profile and branch loops by list permutations.
  [URMLevelFrame](URMLevelFrame.lean) compares each bit with the
  decoded set on the full vertex rank scale.
* [URMLevelIntro](URMLevelIntro.lean) places a new singleton.
  [URMLevelJoin](URMLevelJoin.lean) aligns both children with the
  actual code and patches on the bag. [URMLevelUnary](URMLevelUnary.lean)
  updates visibility at edge and forget instructions.
* [URMLevelProgram](URMLevelProgram.lean) proves separation on
  the active ground and coverage of every global certificate by
  induction. [URMLevelDense](URMLevelDense.lean) compresses labels
  onto consecutive ranks. Distinct positions then give distinct
  elements of `Graph.cells`, and every element occurs. This is
  the permutation used for `ExactLevels`.

### Recompressing the fixed lift (PARTIAL, Lean UNVERIFIED)

[Graph.join_incidence](URMIncJoin.lean) and
[Graph.edge_incidence](URMIncEdge.lean) compare the **same lifted
forest** on original names with the row returned by an accepted
numbered join or active edge step. The child inputs include a
safe original `Source` for each child, its `RowMap`, an injection
on the bag, the discrete `Cut.Ready` hypothesis on the left or
sole child and a common interpretation of exposed scores. The
edge case also needs two active endpoints at their stated ranks.
The lift restores contracted occurrences, copies every exposed
decision and leaves old rejects out. The fresh occurrence keeps
its own decision. The result [Mapped](URMIncSource.lean) gives
the original source with precisely those retained edges, a new
`RowMap` into its reduction from the canonical output and a single
increasing decoding for scores and active ranks. There is no
hypothesis about how the final contractions break ties.

* [URMIncTests](URMIncTests.lean) compares extensions of prescribed
  three-colorings on an observed set, allowing deletions only in
  that set and restricting to any upper set of scores. A fork has
  three color classes separable when it is deleted, each forced
  to agree with it when restored. Every observed nonterminal must
  be a fork for the set to be stable. Agreement on stable sets
  transfers stability and hence composes.
* [URMIncLocal](URMIncLocal.lean), [URMIncContract](URMIncContract.lean)
  and [URMIncTrace](URMIncTrace.lean) replay the contractions with
  arbitrary exposed rejects and a fixed exterior. The eliminated
  vertex has at most two neighbors and cannot be observed on
  either side. Its color can be extended even when the strong
  neighbor is blocked or a segment was opened.
* [URMIncBranch](URMIncBranch.lean) uses the bridge property to
  produce a fork at every remaining private vertex. Consequently
  both reduced vertex sets are stable and equal. Blocking all but
  two vertices detects their adjacency and exact score in
  [URMIncUnique](URMIncUnique.lean). The bridge property excludes
  duplicate occurrences on a retained pair.
* [URMIncNames](URMIncNames.lean), [URMIncPack](URMIncPack.lean)
  and [URMIncScan](URMIncScan.lean) transport the bijections through
  packing, slot resizing and [canonical_maps](URMCutRename.lean).
  [URMIncBlocks](URMIncBlocks.lean) and [URMIncLift](URMIncLift.lean)
  split the chosen support into the original input blocks and
  apply the trace argument. [URMIncSlots](URMIncSlots.lean) decodes
  real bag slots and keeps unused padding separate.

Allowing arbitrary new greedy choices makes the comparison false. On three active
terminals joined by an unselected equal-score triangle, any two
edges form a reduced greedy tree. Different trees cannot be related
by renaming occurrences with the terminals fixed. Give each
terminal an external pendant partner at the same rank to extend
this example to a successful matching.

### Incidence maps throughout the program (PARTIAL, Lean UNVERIFIED)

For a supplied valid nice decomposition, fix linear orders on the
vertices and unordered pairs. Assume the required edges belong to the
graph. [Graph.bundle_iff_linked](URMIncMembership.lean) states that a
specified bundle occurs in the masked expansion exactly when it has
a named derivation for some matching obeying the masks and some
rational assignment. This is before collection. The statement permits
several derivations of equal bundle values.

* [Named](URMIncRebase.lean) combines a safe original forest, its
  reduction and the two bijections with one increasing decoding of
  the active bag ranks and exposed scores. It also records rank
  agreement on the selected edges already introduced.
  [Lineage](URMIncLineage.lean) indexes the derivation by its actual
  support. Each parent uses the support produced below it. At an
  active edge or join the bits on original occurrences copy the
  numbered scan and the parent support satisfies the replay rule.
* [URMIncIntroTrace](URMIncIntroTrace.lean) and
  [URMIncIntro](URMIncIntro.lean) carry a fresh isolated terminal
  through a contraction trace and the new canonical permutation.
  [URMIncForgetSlots](URMIncForgetSlots.lean) inverts the slot move
  only on its image. [URMIncForget](URMIncForget.lean) retains all
  segments in the acyclic scan, then compares the reductions for the
  smaller terminal set. [URMIncVertices](URMIncVertices.lean) also
  handles the empty leaf and inactive introduction.
* [URMIncEdges](URMIncEdges.lean) transports the output permutation
  on an inactive edge and invokes the fixed lift on an active one.
  [URMIncMerge](URMIncMerge.lean) aligns both children to a chosen
  code by extending each visible order to an embedding of the whole
  rational line. Moving the entire derivation preserves all earlier
  choices, including the tie rule on names. The assignments agree
  on the common active vertices since these are bag pins.
* [Graph.guided_linked](URMIncProgram.lean) builds these maps for
  a guided member. The root and matching partition give
  `bundle_incidence`, preserving the bundle, signed weight and
  degree and supplying a graph rank certificate. In reverse,
  [Lineage.member](URMIncMembership.lean) recovers program membership
  from the recorded steps alone.
* [Named.rep](URMIncRep.lean) recovers terminal cuts and the origin
  of every decoded rank from the maps. Each segment carries the
  minimum rank of an original occurrence. For a fixed matching
  [Graph.certificate_iff_linked](URMIncFollow.lean) identifies exactly
  the successful assignments. Given such an assignment, construct the
  codes from its values and use the terminal tests to prove acceptance,
  keeping that same assignment at every node.

### Fixed register programs (PARTIAL, Lean UNVERIFIED)

For a supplied nice tree, [Static.network](URMStaticPlan.lean)
prepares both branches of each edge before receiving the masks
or objective weights. Each row has a presence bit. The key lists
agree in order with the unrestricted run. The masked comparison is
by continuation value, since removing disabled entries can change
the order of collection. The compiler resolves the root key once.
[Static.machine_exists](URMStaticSolver.lean) gives a program
with backward register references, a gate bound and a separate
bound for sequential register reads. The [signed report](SIGNED-COUNTING.md)
gives the formula, the indexing application and the costs still open.
The direct compiler below makes the program explicit. The cost of
assembly in bit operations remains a written argument.

### Bit inputs and index maps (PARTIAL, Lean UNVERIFIED)

The [binary evaluator](URMRoutingTape.lean) takes two strings.
One encodes all instructions and the output pin. The other holds
the masks and biased weights in a fixed numbering of the introduced
edges. At every instruction the circuit reads all input positions
and earlier registers through [Boolean switches](URMRoutingMux.lean).
It computes both arithmetic alternatives and the skip result before
selecting the next cell. [Routing.routed_histogram](URMRoutingSolver.lean)
gives the optimum and size counts on a supplied valid nice tree under
the same weight and requirement hypotheses as the fixed program.

[Routing.routed_indices](URMRoutingIndex.lean) includes the initial
solve, one [count probe](URMRoutingCount.lean) per decision, both mask
updates and index arithmetic. The decision list consists of fixed
edge positions and may repeat them. The [signed report](SIGNED-COUNTING.md)
gives the coverage condition and cost formulas.

### Direct assembly from a nice tree (PARTIAL, Lean UNVERIFIED)

[Assembly.prepare](URMAssemblyMachine.lean) returns code with a
numbered output pin and a count of the key tests during collection.
[Assembly.build](URMAssemblyTree.lean) visits each child once. At
a join it compiles the right subtree after the left and can still
address every result of the left subtree. Tables contain sources,
so repeated uses of a child do not expand its expression. The
[right fold](URMAssemblyCollect.lean) emits at most three instructions
per incoming row, including a possible competition.

[Assembly.generate](URMAssemblyTape.lean) produces the actual program
bits for any numbering of the introduced edges. The [serializer](URMAssemblyStream.lean)
uses just the forward array of edges. [Assembly.checked_spec](URMAssemblyOrder.lean)
orders edges by their sorted endpoints and checks the initial required
set before discarding unnumbered positions. The index maps in this
version visit all positions once. Additional masks are subsets of
the introduced edges. The same magnitude bound and valid nice tree
are required. [Assembly.generate_cost](URMAssemblyCost.lean) bounds
collection comparisons, program length in bits and index gates.
The next step prices the comparison of encoded keys, the initial
subset test on a specified input layout and list access during execution.

The coordinator's bakkie run `verify-20261226e` at `e2383db91aed`
passed the old failure in [URMOutput](URMOutput.lean) and stopped
in [URMSlots](URMSlots.lean). The draft now proves terminal membership
directly in the active case and obtains the child activity agreement
from [RowJoin.order_spec](URMRowJoin.lean). The [verification record](../../../VERIFY-197.md)
gives both diagnostics and the scope of the pending recheck.

### Bit lists and key comparisons (PARTIAL, Lean UNVERIFIED)

The subsequent bakkie check `verify-20261226f` at `aff786699459`
passed the two slot diagnostics. The coordinator reported one error
at [URMNumbering.lean](URMNumbering.lean), line 58, and one
`sorryAx`. The first change after the PDF rebuild `dc69c8573e95`
applies `renameGreedy` to the live subtype with the equivalence
explicit before reducing the endpoint and score projections.
The theorem statement is unchanged. The next bakkie check passed
that line and stopped in the proof of tag erasure below.

[Sequential.executeList_spec](URMSequentialProgram.lean) relates
each prefix of the program to the entire stack of serialized cells
and the untouched suffix. [Sequential.program_spec](URMSequentialSolver.lean)
uses the actual list writer, decodes the answer and supplies the
optimum, size histogram and both index maps. It retains the original
validity, weight, requirement and decision coverage hypotheses.
[Sequential.checked_program](URMSequentialChecked.lean) uses sorted
edge positions and a prefix containing the requirement bits of all
unintroduced pairs, loops included. The [prefix check](URMSequentialGuard.lean)
uses at most $|V|^2$ OR gates. Failure leaves the program unread.

[KeyBits.key_inj](URMKeyBitsRow.lean) records both dimensions and
all fields, including inactive ranks. The [comparison](URMKeyBitsEquality.lean)
uses one XOR and one OR for each common position and one final XOR.
[KeyBits.combined_bound](URMKeyBitsTotal.lean) includes collection,
the final root lookup, the initial test, the tape and one index walk.
The [signed report](SIGNED-COUNTING.md) gives the separate counters.
The bound starts with key strings already available.

### Forward evaluation and decisions (PARTIAL, Lean UNVERIFIED)

The [combined evaluator](URMPulseSession.lean) starts with a
[one-bit guard](URMHeadGuard.lean). A hit writes a disabled answer
and leaves the program unread. Otherwise the answer and either
index walk use the same initial evaluation. The [solver draft](URMPulseResult.lean)
retains the optimum, histogram and restricted inverse laws on a
supplied valid nice decomposition with bounded weights. The
[measured bound](URMPulseUniform.lean) includes the earlier
preparation charges and treats guard rejection separately.

* [Forward selection](URMHeadSweep.lean) locks on the first set
  bit of each pass. A separate register pass can override the
  bank choice. [Serial switches](URMHeadMux.lean) operate on all
  bits of the cell. Each [block](URMHeadBlock.lean) uses the
  sources returned by its earlier passes.
* [Program execution](URMHeadProgram.lean) advances in block
  order. [Evaluation](URMHeadEval.lean) returns the program and
  bank and releases the registers. A [conditioned query](URMHeadQuery.lean)
  also returns the original bank and releases the changed one.
  The [closed expression](URMHeadFormula.lean) covers empty
  programs and arbitrary selector bits.
* [Ranking](URMForwardRank.lean) adds masked contributions to
  one running word. [Unranking](URMForwardWalk.lean) updates
  the remaining index on the way in. For the sorted walk on
  every edge, a [moving selector](URMPulseSource.lean) supplies
  the next position. The [two loops](URMPulseRun.lean) consume
  no position list and release the selector tape.

The [signed report](SIGNED-COUNTING.md) details the remaining
assumptions, including ordered ports, block widths and loop
extents. The full bit-time theorem remains written only.

### Serial arithmetic and conditioned queries (PARTIAL, Lean UNVERIFIED)

The [serial session](URMSerialSession.lean) uses the same guard and
the same one initial solve. The [solver draft](URMSerialSolver.lean)
preserves the optimum, all size fields and both restricted inverse
laws. On rejection the extra charge is zero.

* [Forking a word](URMSerialFork.lean) retains the source and
  produces a second tape. The last-position test supplies the
  [high bias bit](URMSerialConstants.lean). The [multiplier](URMSerialMultiply.lean)
  processes the high bit first and copies the accumulator for
  doubling. The [cell operation](URMSerialCells.lean) computes
  both alternatives, including both bypasses on disabled data.
  [Evaluation](URMSerialReplay.lean) still returns both sources
  and releases every register.
* Each [probe](URMSerialTrial.lean) copies the weights and changes
  the two mask bits [in record order](URMSerialBank.lean).
  The [field pass](URMSerialCount.lean) reads one packed residue.
  The accumulator end test separates consecutive fields.
  [Score comparisons](URMSerialFilter.lean) and the presence bit
  disable the result on an infeasible or suboptimal branch.
* [Mask copies](URMSerialMasks.lean) separate the probe inputs
  from the pending candidates. The [two walks](URMSerialWalk.lean)
  use serial subtraction and addition. The [branch charges](URMSerialBill.lean)
  increase the previous total by at most a factor of sixteen.
  The [uniform estimate](URMSerialUniform.lean) includes preparation
  once under the same validity assumptions.

The [signed report](SIGNED-COUNTING.md) details the additional
costs from ordered input ports to ordered output ports. These
serial routines use supplied field layouts and outer loop extents.
The controller below supplies several of those extents.

### Supplied memory traces (conditional, Lean UNVERIFIED)

The [bit interpreter](URMMemoryScan.lean) reads a unary address,
a write flag and a data bit. It returns to the first memory bit
after each access. The [replay specification](URMMemoryPass.lean)
includes earlier writes, the final memory, all old bits in order
and the full input and output transfers. For either [index walk](URMMemoryUniform.lean)
one such replay preserves the parameter bound if the memory and
access count are polynomially bounded in the input and measured
total. Supplying the trace is a hypothesis. Generating traces for
the remaining circuits and controllers is open.

### Generated row transfers and instruction clocks (PARTIAL, Lean UNVERIFIED)

Two local controllers now have bit inputs and explicit stopping
rules. The [combined estimate](URMExtentMetered.lean) adds the
row costs and the chosen walk's final counter to the entire
previous serial estimate for each direction.
It retains the earlier charges even where two readers perform
the same task.

* The [row reader](URMFrameReader.lean) starts with unary slot
  count $b$ and the next complete frame $1^u0\,1^v0\,x$ on a
  tape with arbitrary suffix. For $u,v\le3b$ the two tags and
  [halving](URMFrameDepth.lean) determine exactly how many bits
  to save. With $d=\lfloor\log_2(7b+1)\rfloor+1$ the payload
  occupies $b(2+d)+v(1+3d)$ bits. The controller receives
  neither a grid of layouts nor a width word.
* From the saved bits a [unary cursor](URMFrameCursor.lean)
  generates the blank cells and all commands. For $h$ frame
  bits the [command tape](URMFrameTracks.lean) occupies $h^2+5h$
  bits. The [transfer](URMFrameTransfer.lean) writes the frame
  from left to right, reads it back in the same order and drops
  the old contents of the blank cells. It returns the memory
  and the readback copy at cost $49\binom h2+123h+6$.
* The [renewed slot tape](URMFrameSupply.lean) supports successive
  calls. The [raw loop](URMFrameRaw.lean) preserves the gathered
  table and its earlier counters. [Search](URMFrameProbe.lean)
  uses the copy through the first hit. The [child passes](URMFrameReturn.lean)
  restore the marked stack and the [description reader](URMFrameSeries.lean)
  consumes a counted group. The [tree sum](URMFrameTree.lean)
  covers repeated scans at joins, duplicate attempts and inspected
  prefixes. These particular transfers require no supplied trace
  or separate polynomial bound on the number of accesses.
* Given unary score exponent and edge count, the
  [program scan](URMExtentRead.lean) recovers the instruction count
  in unary, with at most $39T+3$ operations on a complete $T$-bit
  program. It restores all bits. The [block loop](URMExtentDrive.lean)
  moves one mark per instruction. The [session](URMExtentThread.lean)
  splits the edge marks once on guard success. Each step of the
  chosen [decision loop](URMExtentWalk.lean) consumes one of
  these marks and passes the returned clock, program and original
  bank to the next [probe](URMExtentPlay.lean).
  The [named program](URMExtentNamed.lean) supplies the exact
  length identity used in the proof. The [solver statement](URMExtentSolver.lean)
  retains the optimum, size histogram and restricted inverse laws.

The [signed report](SIGNED-COUNTING.md) gives the prices and
interface assumptions. The row argument ends at the bit tapes.
Converting the bits to dependent ports, constructing the other
layouts and generating a trace for the entire solver remain open.
The instruction scan uses length alone and assumes a complete
program. In this version pin selection and release use lengths.

### Reading the assembled program with unary timers (PARTIAL, Lean UNVERIFIED)

The [guarded controller](URMRibbonSession.lean) takes a unary
weight exponent $B$, the force and permit masks, a histogram
selector, the program and the guarded input. The ordered cell,
socket and mask ports remain typed. The controller derives the
other loop lengths from bits already present.

* [Count the force mask](URMRibbonMeasure.lean), restore it
  and [halve](URMRibbonScore.lean) the count to obtain the
  score exponent. With no edges the exponent is $B+1$.
  [Nested copies](URMRibbonSizes.lean) generate the cell and
  bank lengths. [Cancel](URMRibbonGuard.lean) the bank against
  a copy of the input length. The surplus marks drive the guard.
  On rejection [build two copies](URMRibbonReject.lean) of the
  disabled cell, with one high score bit for the bias.
* On success use the earlier instruction recovery.
  [Field reads](URMRibbonSlice.lean) renew their timers. The
  [instruction reader](URMRibbonInstruction.lean) uses the stack
  of past marks for register selectors. Its size never selects
  a layout. The [selector scan](URMRibbonSweep.lean) visits
  every offer, even after the first hit. A new lock gives a
  register hit precedence over a socket hit.
* Each [probe](URMRibbonBank.lean) patches the raw socket bits
  using the [renewed timer](URMRibbonRelay.lean) and returns
  the original bank. The [decision marker](URMRibbonMarker.lean)
  borrows the edge timer for each read. The [two walks](URMRibbonWalk.lean)
  carry all returned timers and the restored data into the next
  step. Rewind and release stop on empty stacks.
* For $T$ program bits and $H$ bank bits, the indicated tapes
  at every [block boundary](URMRibbonCapacity.lean) occupy at
  most $4T+2H$ bits. This excludes internal arithmetic scratch
  and the enclosing decision state. The [uniform estimate](URMRibbonUniform.lean)
  includes the new allowances, previous clocks, generated frame
  transfers and earlier invoice. The [solver](URMRibbonSolver.lean)
  retains the optimum and histogram on valid rooted nice
  decompositions with absolute weights at most $2^B$. Its
  restricted inverse laws assume both masks use introduced edges.

The [signed report](SIGNED-COUNTING.md) separates the controller
charges from the written interpretation of elementary operations.
Generating the remaining typed circuits and wiring them to the
producer, charging the other stacks and constructing a physical
trace of the whole solver are open.

### Constructing canonical keys (PARTIAL, Lean UNVERIFIED)

The coordinator reported one error in bakkie run
`verify-20261226i` at `2da6e106c6c6`. In
[URMTagRun](URMTagRun.lean) line 20 the injectivity proof for
two tagged exterior names failed. The three axiom reports for
`forgetTag_bij`, `tag_run` and `untag_run` included `sorryAx`.
The first change after the PDF rebuild `99fb4f5e329e` explicitly
projects the equality in the union to the ambient occurrence
type before applying subtype extensionality to the two exterior
names. The next bakkie check passed this line.

[Canon.writeKey_spec](URMCanonKey.lean) starts with dimensions
and the payload of an arbitrary raw row. It returns the exact
tagged encoding of the minimum in [URMCanonical](URMCanonical.lean).
It compares the five decoded fields under both renamings.
The list of candidates is ordered by fields and numeric indices.
The circuit needs no table of canonical labels.

[Canon.incoming_labels](URMCanonIncoming.lean) identifies the
ordered emissions before collection, with repetitions. The
[right fold](URMCanonGather.lean) processes their raw payloads
and stores bit strings with register references.
[Canon.frame_spec](URMCanonStep.lean) supplies the alignment of
the operations at all five kinds of node. The
[root lookup](URMCanonRoot.lean) gives back the prepared machine
and comparison count. The [combined bound](URMCanonTotal.lean)
includes gates for every key construction and the root query.
The [signed report](SIGNED-COUNTING.md) gives the exact costs.

The key circuits use fixed wiring for each set of dimensions.
The next construction supplies the sorted edge layout and the
selector bits.

### Preparing the edge inputs and program (PARTIAL, Lean UNVERIFIED)

The coordinator's bakkie check `verify-20261226j` at `b2334ca7d99a`
reported one application type mismatch in
[Trace.inflate](URMInflateRun.lean) at line 50 and one `sorryAx`
in that theorem's dependencies. The first push after the PDF rebuild
`89dc2fe545ca` simplifies [reopen](URMExterior.lean) on exterior
names before composing the two equivalences. Every exterior name
is active both before and after compression, so the added disjunct
is false. The statement is unchanged. The next bakkie check passed this line.

[Dense.prepareBits](URMDensePrepare.lean) takes the endpoint words
in introduction order, a record per unordered vertex pair in a
fixed order, and binary instruction operands. The dimensions give
the sizes of the two output arrays. The
[carry test](URMDenseEndpoint.lean) and [switches](URMDenseIntroductions.lean)
put each smaller endpoint first. A [membership test](URMDenseMembership.lean)
marks each possible pair, loops included. A [right fold](URMDenseCompact.lean)
keeps the marked records in the [numbering order](URMDenseOrder.lean).
The [columns](URMDenseColumns.lean) give both masks, all weights and
the guard for missing edges from [the same marks](URMDenseBank.lean).

[Dense.arrange_spec](URMDenseLayout.lean) identifies the result
with the sorted input bank, prefix, tags and extra masks. The
[selector decoder](URMSelectorCodes.lean) uses the forward tags
and binary register indices. It expands [both operands](URMSelectorPins.lean)
of every record and the output pin into the
[complete tape](URMSelectorStream.lean).
[Dense.encoded_spec](URMDenseStream.lean) recovers both streams
and [Dense.solver](URMDenseSolver.lean) transfers the guarded
optimum, size counts and inverse laws under the earlier graph
and weight hypotheses. [Dense.prepared_bounds](URMDensePrepare.lean)
includes orientation, [selector costs](URMSelectorCost.lean)
and the [measured counters](URMDenseTotal.lean) for one index
direction. See the [signed report](SIGNED-COUNTING.md) for the formulas.

### Register addresses and branch inputs (PARTIAL, Lean UNVERIFIED)

The coordinator reported that the `Trace.inflate` error was gone
at `618441f27a26`. The next failure in the bakkie check was an
unsolved goal at [URMNumberedSafe](URMNumberedSafe.lean) line 118.
The axiom report for `Edge.full_iff` included `sorryAx`. The first
push after the PDF rebuild `07178a3ea980` reduces the exterior
index in `Fin 1` to zero and applies [score_new](URMEdge.lean)
under [rational](URMNumbering.lean). No statement changed.
The coordinator reported both diagnostics clear at `ff8527f0657b`.

[Template.consume](URMLinkReplay.lean) takes dimensions, endpoint
words, dense records and one list of bits. The [reader](URMLinkReader.lean)
parses ordered [raw fields and action groups](URMLinkFields.lean).
A [group](URMLinkSeeds.lean) can be empty. Each join uses the
Cartesian product of the ordered child tables, with a separate
action list for each pair. These inputs contain neither register
numbers nor selectors. [Template.tape_bound](URMLinkSize.lean)
includes the [lengths of the nested lists](URMLinkGroups.lean).

[Linker.assemble](URMLinkScript.lean) threads a [binary counter](URMLinkCounter.lean)
through the postorder traversal. Each [write](URMLinkWrite.lean)
retains the old counter as both the new reference and a selector
tag. A [carry test](URMLinkOperand.lean) converts an absolute
reference to the backwards address at each use. The [jobs](URMLinkJobs.lean)
and [first-hit scans](URMLinkTable.lean) use these words directly
during the [right fold](URMLinkGather.lean).
[Linker.assemble_spec](URMLinkTree.lean) identifies all records
and ordered rows with the reference assembler and gives the gate
charges. [The last lookup](URMLinkRoot.lean) produces the final
operand. The [register bank](URMLinkTags.lean) comes from the
previous clock words.

[Linker.linked_spec](URMLinkStreams.lean) recovers both streams
and both extra masks. [Linker.linked_solver](URMLinkTotal.lean)
applies the optimum, histogram and inverse laws to this result.
[Template.replay_bounds](URMLinkReplay.lean) charges for reading
the branch description once and for all address arithmetic in
addition to the previous walk costs. See the
[signed report](SIGNED-COUNTING.md) for the formulas.

### Generating branch inputs from a slotted tree (PARTIAL, Lean UNVERIFIED)

The coordinator's bakkie check of `ff8527f0657b` exited 1 with
`sorryAx` reported for `visible_hit`, `fiber_hit` and `join_fiber`.
The first push after `89307d0c36b4` isolates [advance_hit](URMVisibleMerge.lean).
It tests the first move before expanding any more of the signed sum.
The three statements and axiom queries are unchanged. The coordinator
reported that these three dependencies cleared at `02ae50928051`.
That check still exited 1 on [weave_mass](URMClassMerge.lean).
The new proof identifies the guarded contribution at every list
position with the signed singleton test and then applies
`fiber_hit`. The theorem and its axiom query are unchanged.
The coordinator's bakkie run at `f101dedcedc2` no longer reported
`weave_mass`. It exited 1 with zero errors and `sorryAx` lines for
`chain_ext`, `payment_eq` and `chain_mass`. The first change after
`68b99c662162` revises [all three proofs](URMPinnedChains.lean).
Reading the heads indicated by successive directions recovers
the chain. Under the two pin hypotheses this identifies the guards
at each position of the merge sum. The statements and queries
remain in the driver. The coordinator reported that these findings
cleared at `0ef35cf60596`. That run exited 1 with four new
`sorryAx` lines in [URMRankLoss](URMRankLoss.lean) for
`indexed_count`, `row_count`, `entry_loss` and `combine_loss`.

The first push after `e4c75fa0895d` replaces the first proof by a
bijection on reached values. Count strictly smaller tokens in the
whole domain, including padding. Every indexed value has a preimage,
and order reflection on witnesses makes the map injective. The
remaining proofs specialize this result to live pins, compression
and a resized join. All four statements and queries remain. The
effect on the dependency report awaits a fresh bakkie run.

The [canonical sign recount](URMForestRankCheck.lean) connects
these draft statements to the join circuit. For a successful
trial, count distinct live ranks in its final key. Subtract this
count from the merged code length and use the parity of the
difference in place of the emitted sign. The draft gives equality
of the entire ordered join list, with multiplicities.

For [forget and edge](URMForestRecountUnary.lean) use the
child's distinct live rank count in place of the merged length.
Forgetting starts with the old terminal still live. An edge adds
at most a copy of an existing rank. Keep the selected edge factor
separate. Substituting these functions gives [equality of plans](URMForestRecountPlan.lean)
over every commutative ring, even with cancellation at collected
keys. The [root results](URMForestRecountRoot.lean) cover the
optimum and histogram, both as a polynomial and in packed digits.
The [restricted counts and index maps](URMForestRecountIndex.lean)
use the same target score at every probe. These proofs compare
coefficients using common trial rows and success tests. The
implementation retains the original sign circuit. The [focused
log check](urm-repair-log.py) requires 25 reports, including
the earlier repairs. Lean remains **UNVERIFIED**.

[Producer.readProgram](URMProducerInput.lean) takes the width,
weight bound exponent, node, vertex and edge counts and one bit list.
The [tree reader](URMProducerReader.lean) reads the operations, slot
numbers and unsorted edge endpoints in preorder. The
[depth and size bounds](URMProducerLength.lean) include the unary
slot fields. The remaining input has one socket and two mask bits
per unordered pair, including the diagonal. A [vertex counter](URMProducerTags.lean)
and the [ordered pairs of each word with its suffix](URMProducerTriangle.lean)
provide all pair tags. The [dense reader](URMProducerDense.lean)
recovers the records and derives the guard length.

At each node [local trials](URMProducerGroups.lean) generate the
raw rows and [action groups](URMProducerLayers.lean) together.
The [canonical selector](URMProducerSelect.lean) keeps a typed row
with the assembler's bits and price. A [table of keys](URMProducerTable.lean)
preserves the exact order of the unrestricted recurrence, including
the position of each repeated key. This lets the [bottom-up traversal](URMProducerTree.lean)
generate the parent groups without evaluating the weighted program.
[Producer.schedule_spec](URMProducerSchedule.lean) compares the
complete description with the reference for every slot assignment.

The temporary description is written and read once.
[Producer.run_spec](URMProducerInput.lean) recovers the linked
program and its inputs, preserves every appended suffix and counts
the transfers. [Producer.input_solver](URMProducerSolver.lean)
transfers the guarded optimum, histogram and inverse laws on
reference encodings. It assumes a valid nice decomposition and the
weight bound, with the extra masks restricted to edges for indexing.
It supplies no validity test for arbitrary bit strings.

The [producer bound](URMProducerCost.lean) and
[two walk bounds](URMProducerBudget.lean) charge for a second key
collection, an additional orientation per edge introduction, vertex
counter gates, input reads and both temporary transfers. Candidate
visits are counted separately. The [signed report](SIGNED-COUNTING.md)
gives the formulas.

### Assigning slots from vertex words (PARTIAL, Lean UNVERIFIED)

The [reader](URMAllocationReader.lean) takes a nice tree in preorder
with the original vertex words and no slots or bag maps. The
[allocator](URMAllocationTree.lean) walks down from an empty root.
Each [slot](URMAllocationBank.lean) has a live bit and a vertex word.
The [lookup invariant](URMAllocationLookup.lean) identifies the live
positions with exactly the bag image. A lookup returns the unique
occupied match and a vacancy request returns the smallest unused
position. [Updates](URMAllocationUpdate.lean) clear the introduced
vertex or restore the forgotten one on descent. Both join children
use the same array. Scanning the resulting [one-hot addresses](URMAllocationTag.lean)
emits the unary tags of the [reference outline](URMAllocationCorrect.lean).

[Allocation.run_eq](URMAllocationInput.lean) identifies the result
on a valid nice tree with the slotted reader on its corresponding
input, preserving suffixes. [Allocation.named_solver](URMAllocationSolver.lean)
recovers the optimum, size histogram and both index maps under the
same weight and mask hypotheses. [Allocation.named_bounds](URMAllocationBudget.lean)
adds the tree reads, switch and comparison gates, address probes and
prefix writes once per walk.

For an input of $L$ bits and supplied weight precision $B$,
[Growth.uniform_walks](URMGrowthUniform.lean) gives one common
polynomial degree $k$ for ranking and unranking. An initial solve
and either walk use at most
$$
(L+B+2)^k\,2^{(k+270)(t+1)(1+\lfloor\log_2(t+2)\rfloor)}
$$
measured gates, transfers, probes and candidate visits combined.
This bound charges a unit for each visit. The next step measures
the trial gates inside those visits separately.

### Forest masks inside the producer (PARTIAL, Lean UNVERIFIED)

[Stable sorting](URMForestPriority.lean) puts smaller occurrence
identifiers first at equal scores. With this tie rule,
[accepted_iff](URMForestEarlier.lean) characterizes each retained
occurrence by disconnection of its endpoints using all earlier
occurrences. It applies to the reference forest itself. Consequently
the [comparison gates](URMForestScore.lean) and [connectivity
layers](URMForestMatrix.lean) can recover the [full mask](URMForestMask.lean),
including the choice among equally scored parallel occurrences.
A [final test](URMForestGuard.lean) checks loss of any selected
occurrence before compression.

[Numbered inputs](URMForestNumbered.lean) need $d=1+\lfloor
\log_2(7b+1)\rfloor$ bits per endpoint and rank on reached trials.
The [slot interface](URMForestSlots.lean)
widens the words on oversized states.

### Storing and scanning child tables (PARTIAL, Lean UNVERIFIED)

Each node pushes its raw rows onto a [bit stack](URMTableStack.lean)
in emission order. Draining it applies the right fold, so the
last emission supplies the first representative. The linker still
receives every raw row and its action in the original order.

[Insertion](URMTableWordSearch.lean) [stages the query](URMTableBuffer.lean)
on its own stack. A [single pass](URMTableWordLoops.lean)
reads the two unary dimensions and then the indicated fixed
fields. Every [bit](URMTableProbeBit.lean) goes directly to table
scratch. Each paired query bit goes to separate query scratch.
The search accumulates the OR of the XORs, recording any length
mismatch even when the query ends inside a tag. It always finishes
the current record. Popping query scratch above the unread tail
restores the query. No local record buffer is needed for a probe.

The [width calculation](URMTableWordFrame.lean) uses one mutable
word of $h=1+\lfloor\log_2 K_b\rfloor$ bits. Put
$d=1+\lfloor\log_2(7b+1)\rfloor$. For stored dimensions
$u,v\le3b$ the fixed width is $k=b(2+d)+v(1+3d)$.
Compare and save the first tag without counting it. Starting
at $b(2+d)$, add $1+3d$ per one of the second tag. To read a
fixed bit, first add the [all-ones word](URMTableCounter.lean).
Carry means the bit is due and the low word gives the new
remainder. No carry ends the loop, including at zero width.

The $v+k+1$ additions cost $5h$ gates each. Lengthening the
first tag to $3b$ ones leaves the number of additions unchanged.
This gives an upper bound of $\rho_b=5h(K_b-(3b+1))$ gates
per probe, attained for bounded frames with $v=3b$.
The [word probe](URMTableWordProbe.lean) agrees with the
[general reader](URMTableProbeFrame.lean) on stored keys,
including the exact suffix. The width gates are separate from
the comparison gates below.

The [raw reader](URMTableRawFetch.lean) must also return both
dimensions for rendering. A [pair of counters](URMTableRawTags.lean)
uses $d$ bits each. The second counter advances in parallel with
the length calculation. The [reference loop](URMTableRawFixed.lean)
materializes the $k$ bits and leaves the exact suffix. The
canonical label supplies the dimension bounds for a raw row.
The reader works for arbitrary fixed bits at those dimensions.
The [logical buffer](URMTableRawRoom.lean) takes at most
$5b+10bd$ bits. The fixed loop also returns a prefix on short
sources and charges one more carry test than bits read.

The [gate charge](URMTableRawPrice.lean) for one raw pop is
$5d(u+v)+5h(v+k+1)\le\sigma_b=5d(6b)+\rho_b$. Both tags
must have $3b$ ones for equality. The [stack fold](URMTableRawStack.lean)
counts every raw row, including duplicates, and pays no gates
at the stop. Since [each visit](URMTableRawVisits.lean) emits
at most one row, the new gate allowance is $\sigma_b$ per visit.

For a marked length $j$ and $m$ paired positions, the
[probe](URMTableProbe.lean) uses $2m+1$ gates, $4j+4m$ transfers
and $3j+m+3$ tests including the eventual table pops. The
[scratch stack](URMTableScratch.lean) holds the examined prefix
in reverse bit order, including a hit. A hit drains the query.
At a stop the search shifts the query twice onto a fresh stop,
adds a marker and restores the prefix. The [comparison with the
list collector](URMTableInsert.lean) preserves the ordered keys,
the gate count and any suffix after the table.

[Collection](URMTableCollection.lean) on $r$ raw rows making $p$
comparisons uses at most $1+2r+p$ positions. Each allows
$8(K_b+1)$ transfers and $4(K_b+1)+2$ decisions. A probe pays
for the marked record and the paired query bits. Each insertion
reserves one position for staging, the last scratch test and
discarding or installing the query. The [per-insertion identities](URMTableProbePrice.lean)
also give [exact totals](URMTableTotals.lean) from the lengths,
framing and comparison counts without a query trace. Given the
transfer total, the control count can be checked even without
the lengths of the probed records. Including the raw stack and
initial stops, the [excess of writes over reads](URMTableBalance.lean) equals
the final table length. The [same stack reader](URMTableWordStack.lean)
also sums the new charges on the first-hit prefixes. Each node
uses [at most](URMTableWordPrice.lean) $p\rho_b\le 2^{2A}\rho_b$
extra gates for insertion probes. A table stop uses no width gates.

Raw pops add $k+1$ carry tests per record. With its marker and
tags, each marked record of length $j$ costs $j+1$ decisions.
This fits its [existing position](URMTableCollection.lean).
An initial raw stack of $R$ bits including the stop thus takes
[exactly](URMTableRawTotals.lean) $R+r$ decisions to read.
The check on reading and insertion uses neither the raw
dimensions nor the lengths of the probed records.

At [pop boundaries](URMTableSpace.lean) the raw stack and table
together fit in the length of the initial raw stack plus one
stop. At [probe boundaries](URMTableLive.lean) the same allowance
covers the pending raw stack, one marked query, saved bits and
unread table. The [same bound after each bit](URMTableProbeSpace.lean)
uses the fact that a move preserves the combined length of its
two stacks. This bounds logical stack contents. The [capacity
bound](URMTableProbeCounts.lean) for three scalar counts in the
reference reader is separate. The word reader needs the one
length word and the comparison flag across probe steps.
The serial addition and width generation costs below assume
ordered ports. Access to the other stacks and wiring remain open.

The [reader](URMTableTape.lean) takes the bag capacity and bits.
A one precedes each [key](URMKeyBitsRow.lean), whose unary
dimensions specify the body that follows. A zero ends the table.
The [field decoder](URMTableFields.lean) uses the unsigned values
of the two endpoints in order, preserves both masks and selection
bits, and recovers ranks even in inactive fields. A proof that the
prefix came from the writer supplies the ranges. It requires no
default vertex when the vertex type is empty.

The [reference pass](URMTableTurn.lean) moves whole records to
another stack. The [return pass](URMTableRewind.lean) restores
the original table over its suffix and applies the group operation
from last row to first. This gives a right fold and retains empty
action groups. A table prefix alone gives no bound on the tags.
Every row stored by the producer satisfies $u,v\le3b$. This
guarantee holds for every remaining suffix of rows and survives
reversal. The [word pass](URMTableChildTurn.lean) can therefore
use the raw counters on each marked row in both directions.
The [reader](URMTableRelay.lean) retains each one while advancing
the word, closes the tag with a zero and copies each fixed bit
as it supplies the selected port.
Both passes preserve the original record and need no tag countdown.

For a table of $L_X$ bits including the stop and $a$ rows, the
[two passes](URMTableChildRewind.lean) use $4L_X$ transfers,
$2(L_X+a)$ decisions and twice the sum of the raw arithmetic
prices on its rows. Each pass reads and writes one stop and
tests it once. The decision count includes $k+1$ carries per
row per pass and [fits](URMTableChildCost.lean) the original
$a+1$ positions. An empty table needs no adders.

The [group reader](URMStreamChildGroups.lean) returns the
restored bits. The [join](URMStreamChildPairs.lean) carries
the right table in the accumulator during the left return pass.
Each subsequent right scan uses the restored bits. For each
of the three charges $F$, the total for tables $X,Y$ is
$F(X)+|X|F(Y)$ where $|X|$ counts rows.
Excluding the inner groups, twice the decisions exceed the
transfers by $4|X|(1+|Y|)$. This checks the decision count
without inspecting any dimensions.

When the right table is empty the left scan may have no local
visits to pay for it. The [subtree count](URMTableChildVisits.lean)
charges each unary or left scan to its child's stored rows.
Repeated right scans contribute one row per ordered pair at a
join. There are at most $J_{\rm vis}$ stored rows, by the
emission bound, and at most $J_{\rm vis}$ pairs, since each
pair has a candidate code. Thus the [two-pass gate bound](URMTableChildPrice.lean)
is $4J_{\rm vis}\sigma_b$. Including raw pops gives
$5J_{\rm vis}\sigma_b$ in addition to the probe charges.

### Selecting ports from the two count words (PARTIAL, Lean UNVERIFIED)

The [decision tree](URMDispatchTree.lean) reads the low bit
first. At each fork it selects the even or odd subsequence of
the labels. Nesting two trees chooses the continuation for
$u,v$ in exactly $2d$ tests before any fixed bit is read.
The [two controllers](URMDispatchPorts.lean) serve raw and
description reads together, and child reads with a second
output. Each has [at most](URMDispatchSize.lean)
$2[2(7b+1)]^2$ forks and entry points in total.

The [direct pass](URMFusedPorts.lean) fills the ports in order.
The [copying pass](URMDispatchCopy.lean) saves every consumed
fixed bit, including any beyond the ports. Missing ports stay
zero. On arbitrary inputs the [two readouts](URMDispatchSuffix.lean)
agree with the buffered specification, even for wrapped counts.
The relay can supply a missing tag delimiter on a short input.
The copy equals the original record for a complete bounded frame.

Let $E$ count raw emissions including duplicates, and $S$ count
child rows before doubling for both passes. The
[marked stacks](URMDispatchMarked.lean) and the
[description headers](URMDispatchHeader.lean) give
[$4d(E+S)$ tests](URMDispatchCount.lean). The
[raw and child ports](URMDispatchTraffic.lean) cost a write
and advance per fixed bit. The description ports already have
their own charge. Counting a read, advance and decision at
each fork, the [combined allowance](URMDispatchBudget.lean) is

$$
4[2(7b+1)]^2+(36d+10W_*)J_{\rm vis},
\qquad W_*=5b+10bd.
$$

The [bound for both walks](URMDispatchTotal.lean) uses
$J_{\rm vis}\le D2^A$. It prices each controller site once.
Generation of these grid controllers, entry bodies and wiring
remains open. The unary reader above provides a separate route
for framing and copying the bounded rows.

### Serial table counters and width words (PARTIAL, Lean UNVERIFIED)

The [forward pass](URMCounterPass.lean) tests a marker before
reading each bit pair. It pushes the marked sum and retains
the carry. The [return pass](URMCounterReturn.lean) restores
low-bit order and leaves both input tails and the scratch
suffix untouched. The core costs $18w+8$ operations beyond
the $5w$ gates of a $w$-bit addition. With [ordered ports](URMCounterPorts.lean)
the [extra charge](URMCounterAdapter.lean) is $26w+10$ for
$w>0$. At zero width the carry passes through at no cost.
The [probe prefixes](URMCounterRows.lean), [two child passes
and three writer reserves](URMCounterTree.lean) and
[description reads](URMCounterInput.lean) together add at most
eight times the preparation gates. [Both walks](URMCounterTotal.lean)
retain the previous form of the bound.

For the initial length and stride, [push blocks](URMWidthSeed.lean)
of ones over a stop. A [pair pass](URMWidthHalf.lean) consumes
the unary word and emits its parity while saving the quotient.
Repeating for $h$ ports gives the low $h$ bits of
[$b(2+d)$ and $1+3d$](URMWidthBank.lean). The
[call count](URMWidthCalls.lean) includes every inspected
record in insertion and $2(E+S)$ other reads. The
[allowance](URMWidthBudget.lean) pays for both words on every
call, with fixed block extents. The [combined estimate](URMWidthTotal.lean)
includes all three additions to the measured work for ranking
and unranking on valid named inputs.

### Reading the description rows (PARTIAL, Lean UNVERIFIED)

The [reference list reader](URMStreamFrameRows.lean) takes the unary count,
then reads each row directly from its two tags and fixed fields.
It reuses the dimension words and fixed-field countdown of a raw
pop. There are no stack markers between rows. A zero count leaves
the next field untouched. The [tree reader](URMStreamFrameNode.lean)
passes the register buffer from left to right before assembling
the local rows and actions. For sufficient recursion depth and
bounded dimensions it preserves the program, inner gate charge,
read count and suffix on arbitrary fixed bits.

The [producer invariant](URMStreamFrameCost.lean) supplies the
dimension bounds before deduplication. The same rows occur in
opposite orders in the description list and raw stack at each
node. Their gate and carry sums agree, including all duplicates.
This adds at most $J_{\rm vis}\sigma_b$ gates and brings the
total for these readers to $6J_{\rm vis}\sigma_b$.
The [linker](URMStreamFrameLink.lean) charges $k+1$ additional
carry tests for $k$ fixed bits. The tags already contribute
two delimiters, so even a zero-width row has room for the final
test. This leaves every list header available for the count below.

### Reading list counts on one scratch tape (PARTIAL, Lean UNVERIFIED)

The [counter](URMStreamMarks.lean) saves a stop and pushes one bit
for each one in the unary header. Each pop of a one starts an item.
Popping the stop finishes the list. The [field readers](URMStreamMarkFields.lean)
use this rule for both payloads and actions. A join nests the action
reader three levels deep. An empty inner list still costs its stop.

The [tape head](URMStreamMarkHead.lean) points to the first free
cell. Push by overwriting it and stepping right. Pop by stepping
left and reading. The [nested device](URMStreamMarkDevice.lean)
passes the freed space to the next item. The device restores the
live prefix and head position and allows any old bits in the free
cells. Every header bit thus costs one write, one read, two head
moves and one pop test beyond the framing test already counted.
The [carry bound](URMStreamMarkCost.lean) pays for the pop tests
and the fixed-field carries together in one description length.

With $D$ nodes, $E_s$ emitted rows and $U_s$ child row occurrences
over all scans, the [group count](URMStreamMarkGroups.lean) gives
$H_{\rm desc}=2(D+E_s+U_s)$ header bits. Each group contributes a
parent mark and a stop. The scans include all $a+ac$ groups at a
join, even when the right table is empty. The [traffic bound](URMStreamMarkVisits.lean)
for this tape is $4H_{\rm desc}\le 8D+24J_{\rm vis}$, using the
bounds on emissions and scans before any rounding to powers of two.

The [space calculation](URMStreamMarkSpace.lean) accounts for cells
retained when the head returns. A [flat list](URMStreamMarkPeak.lean)
of $j$ items needs $j+1$ cells. While reading the first item, $j$
of those cells are still live. Its scratch is then available to the
remaining items. Taking the maximum over fields gives the
[width bound](URMStreamMarkBudget.lean) $5\cdot 2^A+1$ cells for
this tape, independent of the number of nodes. The later
[streaming loop](URMFusedFold.lean) consumes each item on delivery.

### Returning from the description reader (PARTIAL, Lean UNVERIFIED)

The [traversal](URMStreamReturnStep.lean) descends on arity bits
and returns on a [two-bit stack](URMStreamReturnTape.lean). In
pop order the codes are $00$ for the root stop, $01$ for a unary
parent, $10$ after a left child and $11$ after a right child.
The left return passes the register buffer to the right subtree.
The right return reads the two local lists and assembles the join.

After [the first $2d-1$ transitions](URMStreamReturnRun.lean) of
a $d$-node subtree, the result is ready and the caller's tag is
still on top. The input suffix and the waiting operands of the
caller survive. The [first halt](URMStreamReturnStop.lean) on
the whole description occurs at $2D$ transitions. Each node has
one tag including the stop. Its push and pop together use two
writes, two reads and four head moves. The [return tape](URMStreamReturnSpace.lean)
needs two cells per level including the leaf. The two return tests
per node fit alongside the carry and list tests since the arity
positions were still available in the second description length.
The [linker](URMStreamReturnLink.lean) therefore keeps the same
decision allowance and adds $8D$ units of traffic.

At a join the [waiting stack](URMStreamSavedFields.lean) stores a
unary count followed by fixed-width left operands. The attachment
rule uses their order and ignores their keys. A block with $j$ rows
of operand width $W_{\rm op}$ costs $2(j+1+jW_{\rm op})+6(j+1)$
including the header scratch, its moves and both header tests.
The [sum over joins](URMStreamSavedCost.lean) is at most
$(16+2W_{\rm op})D2^A$, since each left table is bounded by its
own payload count. The register buffer never goes on this stack.

### Waiting operands and local jobs on tape (PARTIAL, Lean UNVERIFIED)

The [single-head writer](URMOperandWrite.lean) uses the same
$P=j+1+jW_{\rm op}$ cells as the earlier block. It writes a zero
and then each operand followed by one. The [reader](URMOperandRead.lean)
steps left before a read and tests only the markers. Prepending
each recovered bit and each completed word restores the original
order. This works with arbitrary old bits beyond the head. The
new price $4P+2(j+1)$ includes both head movements per cell, the
input tests and the pop tests. It replaces the earlier block price
and is at most twice as large.

At a join the [extra tape extent](URMOperandSpace.lean) is the
larger of the left extent and $P$ plus the right extent. Thus a
path with at most $\rho$ [right turns](URMOperandDepth.lean) needs
at most $\rho(1+2^A(1+W_{\rm op}))$ cells above the caller, even
on a long unary chain. The [dispatcher](URMOperandStep.lean)
passes the left register buffer directly to the right child.
The [subtree proof](URMOperandRun.lean) restores the caller's
operands and the [first halt](URMOperandStop.lean) stays at $2D$.

For local assembly, [pair](URMJobPairs.lean) payloads with tasks
until one stream ends. One stack receives marked canonical key
bits. The other receives [instructions](URMJobCode.lean) in
reverse execution order within each job. The [loop](URMJobLoop.lean)
loads or skips, multiplies by the child operands from inside out,
then recovers the key and inserts the result. Popping jobs in
reverse order reproduces the right fold, including competitions
at repeated keys. At most [three operand words](URMJobArity.lean)
are needed per job.

The [meter](URMJobMeter.lean) returns the traversal state and
the job costs together. Its [trace](URMJobTrace.lean) on the
released description counts each node's assembly once. The
[input proof](URMOperandInput.lean) and [solver](URMOperandSolver.lean)
retain the suffix, optimum, size counts and inverse maps. The
[bound for both walks](URMJobUniform.lean) includes at most
$(80+11K_b+12W_{\rm op})D2^A$ for these job stacks. This charge
starts with the two streams supplied to the local assembler.

### Linker table and terminal lookup (PARTIAL, Lean UNVERIFIED)

At each insertion the [job loop](URMIndexLoop.lean) now holds a
[bit stack](URMIndexFormat.lean) between jobs. A one starts a
row. A one followed by a bit stores that bit of its key. A zero
ends the key, followed by the fixed operand. A zero in place of
the next row ends the table. The [probe](URMIndexProbe.lean)
compares the whole key, restoring the query after every row.
[Search](URMIndexSearch.lean) moves skipped rows to scratch.
At the first hit [replace](URMIndexWrite.lean) the old operand
with the reference returned by the competition. On a miss put
a new row above the stop. Rewind the saved prefix in either case.
The invariant includes arbitrary bits below the table and permits
repeated keys.

The reference reader [drains](URMIndexDrain.lean) the whole table
at the node stop. The stack reader below uses this as an allowance.
[Local assembly](URMIndexGather.lean) returns the original result
and job price, the untouched suffix and the additional cost.
The [extent](URMIndexExtent.lean) above the stop is bounded by
the work of the pairs already processed. For node job cost $J$ the
[additional price](URMIndexBound.lean) is at most $15J^2$.
The [three calls](URMIndexStep.lean) preserve each transition and
the [run](URMIndexRun.lean) adds at most $15S_{\rm job}^2$.

The [root scan](URMIndexLookup.lean) takes the first matching
operand on the delivered plain rows. Its [catalog](URMIndexRoot.lean)
uses the same final clock. It adds at most $11K_b+4+7S_{\rm job}$.
The [measured input reader](URMIndexInput.lean) supplies the
[solver](URMIndexSolver.lean) and [both walks](URMIndexUniform.lean).
The [counting report](SIGNED-COUNTING.md) gives the access prices.
Comparison gates remain in the earlier charge.

### Attaching child operands (PARTIAL, Lean UNVERIFIED)

The [cursor](URMAttachFeed.lean) advances one payload for each
available action and writes directly to the job stacks. At unary
nodes the [field reader](URMAttachSeeds.lean) loads a child
operand once per group, even when there are no actions. At joins
[stage](URMAttachStage.lean) the right operands with one marker
per word. For each restored left operand, [scan](URMAttachScan.lean)
one word per inner group and rewind the consumed prefix. The
[outer loop](URMAttachJoin.lean) uses that restored stack for
the next left operand. The [live bits](URMAttachSpace.lean)
on the two right stacks together fit the right child's table
extent, apart from fixed ports.

On arbitrary inputs the cursor still charges for visited actions
after the last payload. For generated descriptions the [ordered keys](URMAttachKeys.lean)
agree with the producer after every collection. The
[group counts](URMAttachGroups.lean) therefore match the child
row counts. [Induction on the outline](URMAttachAligned.lean)
gives [exhaustion](URMAttachFull.lean) of every payload stream,
including at joins. This holds on [released descriptions](URMAttachReleased.lean)
with an arbitrary suffix.

The [transition](URMAttachStep.lean) and [run](URMAttachRun.lean)
return the same state and prior counters. The [added work](URMAttachTrace.lean)
is at most $(12+9W_{\rm op})L_{\rm desc}+8S_{\rm job}$. The
[local allowance](URMAttachAllowance.lean) uses the action
headers. The [subtree inequality](URMAttachBound.lean) reserves
eight units per returned table bit, so each right child pays for
staging just once. The [linker](URMAttachLink.lean) and
[input reader](URMAttachInput.lean) feed the [signed solver](URMAttachSolver.lean).
The [new allowance](URMAttachBudget.lean) fits the same exponent
in [both walks](URMAttachUniform.lean).

### From the description directly to the job stacks (PARTIAL, Lean UNVERIFIED)

The description puts payloads first. As each arrives, normalize
the row and put the key on the key stack. Read the actions next
and push the jobs on the other stack. The [commutation proof](URMFusedBank.lean)
moves the first job push past all later key pushes. Induct on
the pairs using the equal lengths above. The two passes recover
the previous stacks, gate count and work reading. At every item
boundary [four times the occupied cells](URMFusedSpace.lean)
fits the node's job charge.

The [reader](URMFusedSink.lean) updates an accumulator instead
of saving decoded items. The [header loop](URMFusedFold.lean)
recovers input order and preserves the previous scratch contents
and counters. A [seed](URMFusedSeeds.lean) writes a task using
the current ports. A [unary group](URMFusedUnary.lean) loads the
child once. At joins the [inner pass](URMFusedRight.lean) moves
one marked word per group and the [outer pass](URMFusedJoin.lean)
uses the restored tape for the next left operand. On a generated
description [each transition](URMFusedPrefix.lean) agrees with
the paired reader. This includes [short observations](URMFusedExecute.lean).
No claim of agreement is made for mismatched internal streams.

The [countdown](URMFusedPorts.lean) feeds one row bit per
available port. Its [payload reader](URMFusedPayload.lean) needs
no indexed buffer for the row data. For $P$ data and seed bits
including both action flags, the [extra charge](URMFusedDelivery.lean)
is $L_{\rm desc}+2P\le3L_{\rm desc}$. Count one input move per
bit and one write and advance per port. The [named reader](URMFusedInput.lean)
and [solver](URMFusedSolver.lean) keep the suffix, optimum,
histogram and index maps. The [two bounds](URMFusedTotal.lean)
pay for port delivery once, assuming the layout for each field.

### Passing the marked table directly to the parent (PARTIAL, Lean UNVERIFIED)

The [job loop](URMHandoffStop.lean) returns its insertion stack.
A [pop](URMHandoffPop.lean) supplies one key and one fixed word.
The [consumer](URMHandoffFold.lean) can stop immediately after
that word, as the [terminal scan](URMHandoffRoot.lean) does on
the first equal key. A [unary group](URMHandoffUnary.lean)
uses one operand directly. At a join [save](URMHandoffBranches.lean)
the left operands on the waiting tape, visit the right child,
then [recover](URMHandoffRestore.lean) the left words in reverse
order onto another marked stack. The first left word is on top.
The [outer loop](URMHandoffJoin.lean) takes one such word per
group. It reuses the right scan and rewind.

The [insertion invariant](URMHandoffShape.lean) and
[transition invariant](URMHandoffInvariant.lean) give complete
tables with a final stop. [Every observation](URMHandoffSample.lean)
agrees after projecting the stack to the reference list. On a
generated description the [final bits](URMHandoffExact.lean)
encode the ordered root table exactly. Including its stop this
uses at most $S_{\rm job}+1$ bits. The two [operand stacks](URMHandoffSpace.lean)
fit within the two child extents, excluding fixed ports and scratch.

The [transfer charge](URMHandoffCost.lean) pays for port writes,
advances and the left stack rewrite. The [subtree bound](URMHandoffTree.lean)
is $S_{\rm hand}+6E_{\rm out}\le 8S_{\rm job}+S_{\rm attach}$.
The [reader](URMHandoffInput.lean) uses the new [terminal link](URMHandoffLink.lean).
Its [solver](URMHandoffSolver.lean) gives the same optimum, counts,
suffix and inverse maps under the existing hypotheses. The
[named allowance](URMHandoffBudget.lean) applies once before
[either walk](URMHandoffTotal.lean).

### Generating rank codes in order (PARTIAL, Lean UNVERIFIED)

At an insertion or join the [layout](URMCodeLayout.lean) keeps
one coordinate per bag position. Inactive positions are constant
zeroes. Insertion places the new pin before the old occurrences.
A join uses the left then right occurrence blocks. The active
coordinates name every pin exactly once.

After locating a group the producer [writes and reads](URMCodeSource.lean)
the untagged child row once. For a join it concatenates the two
rows, left first. Given their dimensions the split and all field
offsets are fixed. A [single fetch](URMCodePayload.lean) supplies
the activity bits to the counter and the child fields to every
admission test. A child with $m$ occurrences contributes
$2b+m+(b+3m)d$ bits in each direction on reached rows. Call the
sum over the children $U$.

The [counter](URMCodeClock.lean) counts the enable bits once to
get the largest digit. From all zeroes, emit a padded array and
advance the registers from right to left. A [blank](URMCodeWheel.lean)
passes the carry. A live digit holds without carry. With carry,
it increments or wraps to zero and passes the carry.
The [suffix argument](URMCodeCycle.lean)
gives a full run for each leading digit. The [trace](URMCodeTrace.lean)
therefore agrees with the [product](URMCodeProduct.lean) in
[Program.enumerate](URMProgram.lean) order. The [phase flag](URMCodeWriter.lean)
starts clear. The first carry out ends the run. The [trace from
reset](URMCodeRaw.lean) proves termination without a step count.

At every phase the [counter bank](URMCodeBank.lean) stores the
largest digit, the flag and each enable with its register word.
Write and read back $B_d(h)=d+1+h(d+1)$ bits before testing the flag,
including at reset and on the final carry. The fetched values
drive the [loop](URMCodePump.lean). Each clear phase writes one
raw record, a one and $hd$ bits, then reads it immediately. The
terminal phase writes and reads one zero. This replaces the
full raw tape in the [reference sweep](URMCodeSweep.lean).

A [single fetch](URMCodePacket.lean) supplies all the words to
the [admission circuits](URMCodeGates.lean), including the blanks.
The stack starts with a stop. Push the complete marked record
on success and leave the stack alone on failure. The [loop
invariant](URMCodePumpTrace.lean) gives the passing records of
the processed prefix, newest first, over any suffix. The
[stack reader](URMCodeDrain.lean) pops one record at a time.
It uses the [range proof](URMCodeBounded.lean) to interpret each
pin word directly and restore membership. Even a zero-width
record consumes a marker. The final zero leaves the suffix intact.

The [rank test](URMCodePadded.lean) counts strictly smaller enabled
words with multiplicity at every target. A [guard](URMCodeMasked.lean)
accepts disabled targets unconditionally. The [child tests](URMCodeSides.lean)
compare every ordered pair of padded positions. The child's own
mask controls the old comparison. The first child's mask guards
both axes of the result, including for the right child. Joins
also require identical activity and disjoint coverage. Admission gate
prices now depend only on dimensions. Neither test constructs a list
of the active positions.

Even malformed child bits give a [bounded writer and filter](URMCodeBitCost.lean).
The left mask determines the proposal count, and the output length
cannot exceed the raw length. For encoded children a proposal passes
exactly when its live
words represent [a unique admitted code](URMCodeAccepted.lean).
This holds even for nonzero padding. The writer pads with zero,
and the [two filtered lists](URMCodeAdmission.lean) agree with the
reference lists position by position, including distinct codes
that lead to the same destination.

With $p$ pins in $h$ positions and $d$ bits per register,
$N=(p+1)^p$ proposals cost $5hd+Nh(10d+6)$ generation gates.
If $M$ pass, the child record, bank, raw tape and stack together
move $U+(N+1)B_d(h)+(N+M)(hd+1)+2$ bits each way.
The [logical space bound](URMCodeRoom.lean) for the raw tape and
stack at any phase is $1+\min\{Nj+1,Mj+j\}$ bits with $j=hd+1$.
This allows for the initial stack stop and the temporary record,
even on a miss after all $M$ successes. The bank is separate.
The [two loops](URMCodeSource.lean) also count $N+1$ phase tests,
$N+1$ raw markers, $N$ admission decisions and $M+1$ stack markers.
The [allowance](URMCodeAllowance.lean) is seven control observations
per visit. A join with no pins and a single passing code consumes
all seven.

### From passing bits to the linker (PARTIAL, Lean UNVERIFIED)

The [stack](URMCodeStack.lean) supplies the last admitted code
first. Applying a step before each subsequent pop implements a
right fold on the original order. Prepending recovers the list. The
[producer](URMStreamCodes.lean) instead uses each code to run a
[trial](URMStreamTrials.lean) and update three bit writers. A failed
join still pays its gates. An occupied insertion slot discards
the output while retaining its cost. [Edge trials](URMStreamEdges.lean)
attach skip or take before concatenation, even when both rows agree.

A [writer](URMStreamWriter.lean) prepends bits to any suffix and
counts just the new writes. [Combining groups](URMStreamBlock.lean)
composes stack pushes in reverse record order and appends raw
payloads and actions in script order. The list writer accumulates
unary marks alongside the bodies. Closing a group inserts one
delimiter. Empty groups retain their position. The [node](URMStreamNode.lean)
runs the stack writer on a stop, drains it for the parent and
passes up a writer for the description. The [word implementation](URMStreamWordTree.lean)
feeds the child tapes into the two-pass word reader. For [each node
type](URMStreamWordBatch.lean), the stack writer emits the raw rows
of the reference transition. The [drain](URMStreamWordNode.lean)
returns the same parent tape and charges raw and probe arithmetic
once, even at a join that repeatedly scans the right child.

The [tag writer](URMTableTagWriter.lean) adds the all-ones word
to a dimension word and emits the carry. A one leaves the old
value minus one in the low word. A zero ends the tag. Thus the
two [output fields](URMTableTagFields.lean) take $s=u+v+2$
tests and $5ds$ gates, even when either dimension is zero.
At the [gathered columns](URMTableTagColumns.lean), the low $d$
wires of each $(d+1)$-bit size suffice. Both counts fit because the
corresponding input dimensions are below $2^d$.
The [raw writer](URMStreamBlock.lean) shares one result between
the stack and the description. [Collection](URMTableWordStack.lean)
and [linking](URMStreamTagLink.lean) each generate the tags of
the canonical key. Both dimensions survive normalization.
Even with fewer jobs than payloads the [description reserve](URMStreamTagReserve.lean)
pays for every linked pair. The fixed root key has two constant
zero tags.

These three charges fit the [raw position](URMTableCollection.lean).
Its reader and the writers take $4s+k+2\le4K_b+2$ decisions.
The [extra gate bound](URMTableTagPrice.lean) is
$J_{\rm vis}\theta_b$ with $\theta_b=15d(6b+2)$, since each visit
emits at most once. This counts duplicates. Supplying the dimension words is still open.
The following stack implementation charges for retaining the bits.

The [linker](URMStreamLink.lean) reads the description and assembles
each subtree in one traversal. At a join the right subtree receives
the buffer left by the left subtree. The [field readers](URMStreamFields.lean)
charge decisions for both arity and action bits, for both unary
dimensions and for all unary list lengths. The [round trip](URMStreamPrice.lean)
preserves a suffix and identifies the exact control charge. Each
charged bit is read once. On valid inputs the total is bounded by
the description length and is independent of weights and masks.
The original framing and description transfers together cost
at most three units per bit. The row carries, scratch operations
and pop decisions are accounted for separately above. The control bound in `prepare_total` also
covers the code loops, child scans and table collection.

### Storing the writer output (PARTIAL, Lean UNVERIFIED)

[Five stacks](URMSpoolBank.lean) hold two sets of unary marks,
two bodies and the raw pile. Each arriving key bit goes to both
the pile and a field temporary in [one pass](URMSpoolBits.lean).
Reversing the temporary prepends a field. The pile is reversed
only at node completion. Thus if a group emits $a,b$ in that
order, the description has $a,b$ and collection pops $b,a$.
The two destinations agree on the bit order within each field.
[Closing a group](URMSpoolGroups.lean) consumes marks up to a
local stop. It preserves the enclosing marks and adds one, even
if no trial succeeded.

The [trial callbacks](URMSpoolTrials.lean) and [admitted-code
reader](URMSpoolCodes.lean) act on these stacks directly. The
[child scans](URMSpoolScan.lean) reuse the restored right tape.
[Each node](URMSpoolLayer.lean) sends the resulting pile to the
word collector. The [shared stack](URMSpoolArchive.lean) receives
the arity before descent and both local frames after the children.
[One final reversal](URMSpoolTree.lean) recovers the original
description on any suffix. The [two heads](URMSpoolHead.lean)
can start with arbitrary dirty cells. The [release proof](URMSpoolExtent.lean)
gives $2L_{\rm desc}+1$ live cells just before release and a first
stop on marker test $L_{\rm desc}+1$.

From the delivery of the fields, the extra charge is at most
$40L_{\rm desc}+5$ for a whole tree. This counts reads, writes,
moves and marker tests. [The input comparison](URMSpoolInput.lean)
preserves the program, guard and unread suffix. [The solver](URMSpoolSolver.lean)
has the same optimum, size counts and inverse maps. [The walk
bound](URMSpoolUniform.lean) adds the measured writer work once
to the full previous allowance, retaining even the old writes.

### Projection, rank indices and local guards (PARTIAL, Lean UNVERIFIED)

[Two membership tests](URMForestPresence.lean) per possible value
use the old terminals and all occurrences, then the new terminals
and the occurrence names left by compression. [XOR](URMForestParity.lean)
accumulates the values lost between these sets. The [sign bit](URMForestProjection.lean)
therefore flips once for a lost class regardless of its multiplicity.

The row index has a different domain. [Masked counters](URMForestRankCount.lean)
count strictly smaller tokens with repetitions, including every
inactive bag slot. A [bijection](URMForestRankArray.lean) identifies
the enabled positions with the tokens of the output row.
[Reading those counters](URMForestRankRow.lean) in the prescribed
order supplies the indices. Thus [emission](URMForestEmit.lean)
uses the computed sign and rank fields together. The two circuits
use the original rank words and the original occurrence names.
An [active introduction](URMForestActivate.lean) runs the rank
array with all output tokens enabled.

The [matching tests](URMForestMatching.lean) check coverage at a
forget, and activity, coverage and rank equality at an edge.
The [minimum circuit](URMForestMinimum.lean) forms the new edge
rank. [Score buses](URMForestFeed.lean) supply the actual inputs
of the [unary trials](URMForestUnary.lean) and [joins](URMForestJoin.lean).
The [insertion groups](URMForestInsertBatch.lean) count every
admissible code. The [other groups](URMForestGroups.lean) charge
both edge decisions, every forget and every admissible join code.
A failed guard still incurs the full charge.

### Compression choices, updates and row fields (PARTIAL, Lean UNVERIFIED)

The [compression circuit](URMForestCompress.lean) starts with the
pass bit at every vertex and ANDs that bit with each retained
occurrence. It takes the terminal mask, original scores and endpoint
words. The [reference reduction](URMReduction.lean) supplies the
specification. The circuit generates its own commands.

For each vertex the [degree test](URMForestDegree.lean) checks both
ports of every live occurrence, counts hits and checks the cutoff
of two. The [vertex selector](URMForestCandidate.lean) keeps only
live nonterminals passing this test. The [name encoder](URMForestFirstName.lean)
returns the least eligible name and a separate enable bit. A zero
word can mean either vertex zero or no vertex. To distinguish them,
the [command circuit](URMForestCommand.lean) gates every incidence
at that word by the enable. The [occurrence selector](URMForestStrongest.lean)
then chooses the strongest incidence. It uses the [score comparator](URMForestScore.lean)
with ties going to the largest identifier. The earlier forest scan
uses the smallest identifier.

Each [round](URMForestRound.lean) feeds both names to the [deletion
circuit](URMForestDelete.lean). The matching occurrence drives two
word selectors. The [endpoint switches](URMForestRedirect.lean)
choose its other vertex and substitute it in every port, including
ports of disabled occurrences. An isolated vertex loses only its
mask bit. The draft [compressRounds_prefix](URMForestRounds.lean)
compares the frame after any number of rounds with [reference log
replay](URMForestReplay.lean) and identifies both fields of the
next command. Each removal shortens the vertex list by one. Thus
$v$ rounds suffice, including idle rounds after the last removal.
[Reading the frame](URMForestReadFrame.lean) recovers both masks
and all ports. The [typed result](URMForestReduction.lean) uses the
reference tree only to prove validity.

A [lower count](URMForestAddress.lean) produces an address for each
bag slot and each surviving occurrence in original identifier order.
The final count gives the length. [Column switches](URMForestGather.lean)
read the unique enabled source at each lower address and leave
zero beyond the length. The [endpoint tag](URMForestPorts.lean)
selects either the full bag or the surviving private block.
The [four columns](URMForestColumns.lean) contain the bag flags and
indices, the occurrence flags and indices, and the two endpoints
separately. [Reading the columns](URMForestReadColumns.lean)
preserves all fields in order. [The emitted entry](URMForestGatherEntry.lean)
uses the two varying lengths from the size words and the computed
projection sign. A failed scan runs idle rounds with empty masks
and discards the entry.

The [table traversal](URMForestAcross.lean) preserves multiplicity.
[Forest.build_all_carries](URMForestProducer.lean) covers the raw
and child carries and all three tag writers in the original test allowance. [Forest.wordRead_eq](URMForestWordInput.lean)
identifies the complete value and transfer count with the
[earlier reader](URMForestInput.lean) on any string. It adds the
raw, probe and child gates, the raw and child carry tests and the
output tag charges of the decoded tree. The [new reader](URMForestFrameInput.lean)
also charges description row arithmetic, carries, scratch reads,
writes, moves and decisions for list counts and return tags.
The loop needs the supplied count to cover all nodes in the
generated description. On valid
named inputs [the supplied node count suffices](URMForestFramePrepare.lean),
including when arbitrary bits follow the dense fields.
[Forest.scan_solver](URMForestSolver.lean) transfers the
optimum, histogram and indexing results on valid encodings under
the same weight and mask hypotheses. [Forest.framedPrepare_bounds](URMForestFramePrepare.lean)
bounds all three counters accumulated in the producer. Alongside
the per-node and per-visit allowances in `Forest.uniform_scans`,
[Forest.uniform_metered](URMForestUniform.lean) uses the actual
gate, traffic and control totals and the [waiting operand charge](URMForestSavedInput.lean)
for both walks. The [signed report](SIGNED-COUNTING.md)
gives the formulas.

### From the producer to a session on bit strings (PARTIAL, Lean UNVERIFIED)

[Six generated transfers](URMRawInput.lean) carry the program,
guarded bank, unary precision word, two masks and size selector.
The [receiver](URMRawRequest.lean) takes those six bit strings and
one rank or unrank request. It obtains the edge count from the
force word and the instruction count from the restored program.
Its [block loop](URMRawStep.lean) reads the flags, both seeds and
the four selector lists. The [sweeps](URMRawSelect.lean) retain
the first selected word, continue to exhaustion and restore the
file. A [lock bit](URMRawStore.lean) distinguishes a zero-width
hit from a miss. The [physical pass](URMRawFind.lean) costs at
most $j(32d+9)+3$ for $j$ rows of width $d$, including rewinding
and delivery. Both [arithmetic alternatives](URMRawBypass.lean) operate on
the live bit, score and histogram split from the raw words.

A [field reader](URMSpindleRead.lean) with six tape heads handles
padding and renewal. The [space estimate](URMSpindleSpace.lean)
counts vacated cells at every transition. For a [conditioned
probe](URMRawBank.lean), a copy of the required mask drives
[repeated socket reads](URMSpindleReplay.lean) on the same heads.
The ordered data, restored source and returned timer feed the
next operations. The [sum over a solve](URMRawSum.lean) counts
the program and file reads separately from score scratch.
The [combined sum](URMRawBill.lean) replaces file fields by
full selector passes, counting each field once. It fits the
earlier allowance even for short input tapes.

The [result](URMRawSolver.lean) states the optimum, histogram and
restricted inverse laws for the actual answer and request words.
It assumes a valid rooted nice decomposition, the weight bound
and correctly shaped words. The inverse laws require the two
masks to be subsets of the introduced edges. The [common
bound](URMRawUniform.lean) covers delivery and the additional
routing allowances in both directions. The producer still takes
dimensions and the request is supplied as bits. A single physical
trace covering the producer, evaluator and all intermediate
storage remains open.

### Persistent files through both walks (PARTIAL, Lean UNVERIFIED)

The [evaluator](URMStoragePlay.lean) keeps two sets of seven
heads through every block and the final pin. The [selector
controller](URMStorageControl.lean) uses two bits to remember
whether a row has been selected and whether to keep this row.
Its [termination argument](URMStorageControlRun.lean) uses the
remaining selectors and the current phase. Each [completed
lookup](URMStorageControlPick.lean) returns the same result,
heads and charge as the earlier pass, including on a hit of
width zero. Reusing the emptied hit stack for [ordered
writes](URMStorageFiles.lean) costs $10c+2$ per cell of $c$ bits.
The [space bounds](URMStoragePrefix.lean) count live and
vacated cells at each block boundary and [at exit](URMStoragePrice.lean).
They cover the two files and, at exit, the answer head.

One [execution](URMStorageLedger.lean) returns the answer and
two counters. The first includes clock copies, program reads,
file lookups, writes, step marks, rewind and register release.
The second counts [socket updates](URMStorageChoice.lean),
operand copies, [score splitting and assembly](URMStorageArithmetic.lean),
[register and bypass cleanup](URMStorageRetire.lean) and
[both block switches](URMDecisionSwitch.lean).
The [initial evaluation](URMStorageWalkStage.lean) retains the
answer while extracting its target. Each [probe](URMStorageWalkProbe.lean)
retains the target and selector while filtering the new answer.
The [session](URMStorageWalkSession.lean) carries both counters
through rank and unrank. For the earlier session charge $p$
their bounds are $p$ and $8p$. The first includes setup and
branch allowances. The second vanishes on rejection.

The [delivered receipt](URMStorageWalkInput.lean) agrees with
the earlier one, including the answer, index and transfer fee.
The [solver](URMStorageSolver.lean) inherits the same hypotheses
and conclusions. The [combined estimate](URMStorageUniform.lean)
retains the earlier extra routing allowance of at most $9p$,
including overlap. The resulting $18p$ fits the previous factor
of 21. The [counting report](SIGNED-COUNTING.md) separates the
counters from the arithmetic, transfers and remaining allowances.

### A trace through the indexing decisions (PARTIAL, Lean UNVERIFIED)

The [outer interpreter](URMDecisionInterpret.lean) starts on
the named input, dimensions, precision, size selector and
request. Its [transitions](URMDecisionMachine.lean) produce
the program, deliver six words and check the guard. A failed
guard returns the disabled answer. A passing check performs
the first evaluation and opens the requested walk. Each
[round](URMDecisionDrive.lean) takes one decision mark,
advances the marker, probes the exclusion branch and commits
the new masks. A final transition drains the marker and both
redundant words. The phase order and number of remaining marks
[prove termination](URMDecisionOrder.lean) without a supplied
step bound in the draft.

One [reader](URMDecisionTick.lean) handles set, clear, switches,
subtraction and masked addition. It turns scratch onto the
vacated left input. Every [prefix](URMDecisionCapacity.lean)
fits the initial physical cells plus one per left bit. This
bound applies to one paired pass. It allows stale cells on
all three heads. With $g$ gates per position, equal lengths
$a$ cost $(14+g)a+2$. Short right inputs save two per padded bit.

A third counter follows the marker, [mask copies and changes](URMDecisionMasks.lean),
[index arithmetic](URMDecisionIndex.lean), startup and cleanup.
It is zero on rejection. For $m$ introduced edges it is
$232m^2+112m+14$ on accepted [unranking](URMDecisionDown.lean)
and $197m^2+93m+16$ on accepted [ranking](URMDecisionUp.lean).
Either fits $p$. The [trace](URMDecisionTransport.lean) sums
delivery and all three counters. Charging one more per
transition and retaining the extra routing allowance gives
at most $20p+3$ before delivery and the other separate terms.
The [solver statement](URMDecisionSolver.lean) combines the
trace, return value, optimum, histogram, restricted inverse
laws and a [uniform bound](URMDecisionUniform.lean) on these
accounts. Each outer transition still invokes subroutines.
The production cost is in the separate earlier account.

### Cell arithmetic on tape heads (PARTIAL, Lean UNVERIFIED)

The [evaluator](URMDecisionSwitch.lean) now computes the product
and competing cell on the split input heads before either switch.
The [score passes](URMMillScores.lean) generate the bias, compare in
both directions, drain the difference words and apply the bypasses.
The [histogram passes](URMMillCore.lean) multiply, add independently
gated inputs and apply both bypasses. A tie admits both contributions.

The [multiplier](URMMillInterpreter.lean) uses six heads. Each
[action](URMMillAtom.lean) is one dispatch, pop, push or two-input
gate. A [fixed list](URMMillTable.lean) of 749 command occurrences
covers every prefix, independently of the two widths. On $u$ and
$v$ bits the result is the low $u$ bits of the product, at cost
$33uv+23u+14v+10$. The [peak](URMMillBounds.lean) counts live and
vacated cells. It fits the initial cells plus $3u+v$, including
pauses inside an addition. No step limit is supplied.

Write $k=(m+1)^2$ for the histogram width and $s=n+1$ for the
score width. Both outputs together cost $C=33k^2+164k+297s+83$.
The [sum](URMMillTotal.lean) counts $rC$ for $r$ blocks on
any bank, even when the bypass wins.

### Paired arithmetic and exclusion counts (PARTIAL, Lean UNVERIFIED)

The [paired interpreter](URMShuttleRun.lean) splits the earlier
reader into individual gate, dispatch, pop and push actions.
It handles all twelve settings, including the whole-cell switches.
For $a$ left bits, $b$ right bits and $g$ binary gates per
position, the [path](URMShuttlePath.lean) takes $(6+g)a+2$
actions at cost $(14+g)a+2-2\max(0,a-b)$. At every [prefix](URMShuttlePrefix.lean)
the control belongs to a list of 1,070 entries and scratch needs
at most the greater of $a$ and its initial capacity. The other
two heads keep their initial capacities.

Put $w=m+1$. A [four-head loop](URMSieveLoopRun.lean) consumes
one selector bit per packed field. It adds the enabled fields
modulo $2^w$, reusing the accumulator and scratch at each step.
The scan takes $w(13w+3)+1$ actions and on fresh heads occupies
[at most $w^2+3w$ cells](URMSieveLoopSpace.lean), excluding the
initial fork. Including that fork, both score comparisons and
the output mask, each [filter](URMSieveFilter.lean) costs
$Q_{\rm filter}=82s+21w^2+45w+25$.

The [joint traversal](URMSievePlay.lean) returns the updated
files and charges from the same solve. The [interpreter](URMSieveRun.lean)
adds a fourth charge to the previous trace. Its [call sequence](URMSieveSession.lean)
follows from screening and the remaining marks. Rejection costs
zero for arithmetic. Acceptance costs $(m+1)rC+mQ_{\rm filter}$
for the initial solve and $m$ exclusion probes, including their
filters. This [fits twice the earlier serial invoice](URMSieveInvoice.lean).
The uniform estimate retains that invoice in full.

### Generating a join test and bounding the file heads (PARTIAL, Lean UNVERIFIED)

The [join writer](URMEmitSpool.lean) can feed a staged admission
tape to the existing code reader. For each child pair it needs the
same compatibility bit for all proposed rank codes. A slot passes
if the activity bits agree and the coverage bits are never both
set. The [staging pass](URMEmitStage.lean) takes two child payloads
on separate heads and a unary bag width $b$. Four [six-head field
reads](URMNeedleRun.lean) share the renewed timer. Each reads
one field and pushes only real bits onto the save head. Two
[returns](URMForkStepTurn.lean) restore both payloads.

The [generator](URMEmitProgram.lean) writes $12b$ program bits
from the timer. Its [interpreter](URMEmitReplay.lean) fetches
five instructions per slot, computing XOR, AND, OR, complement
and a running conjunction. Including the staging and returns,
this [costs at most $168b+12$](URMEmitAdmission.lean) per pair
and fits 34 times the existing gate charge. During generation
and replay, even the [parked heads](URMEmitParked.lean) fit in
the two payload widths plus $33b$ cells. The [child tally](URMEmitChild.lean)
is unchanged. The [two scans](URMEmitStore.lean) include every
pair, even if it rejects all proposals. On the [decoded tree](URMEmitTree.lean)
the sum fits 34 times the producer gate tally. The [named
estimate](URMDecisionJoin.lean) charges this sum on top of all
earlier terms. This stage assumes two payload heads and a clock.
The next stage accounts for reading marked rows and distributing
the result to the remaining admission tests.

The [fork](URMForkStepRun.lean), [ordered prepend](URMForkStepTurnRun.lean),
[score comparison](URMDrainStepRun.lean) and [final cleanup](URMDrainStepClose.lean)
now run one head action or gate at a time at the indicated call
sites. The [selector invariant](URMRoomPick.lean) bounds the two
file heads by the file length each, and each clock, field and
hit head by one field width. Vacated cells count throughout.
Thus repeated lookups reuse the same capacity. For a bank of $A$
bits, socket width $d$ and cell width $c$, the fourteen persistent
heads occupy [at most $2(A+jc)+5(d+c)$ cells](URMRoomDeck.lean)
after $j$ blocks. The [solver](URMDecisionSolver.lean) includes
a [boundary bound](URMRoomSolve.lean) for the opening and each
exclusion solve reached by either walk. It counts live program
and parser bits and the full step clock as well. The answer
adds at most $c$ cells to the final file bound.

### Inspecting marked rows and admitting proposals (PARTIAL, Lean UNVERIFIED)

The [packed inspection](URMFeedPair.lean) starts with the two
child heads at their row markers and a word of length $b=t+1$.
A fork restores that word and supplies a unary clock. On a row
with $n$ private names and $m$ occurrences the [header
reader](URMFeedTag.lean) treats the marker as one more bit in the
first unary tag. The two tags consume $n+m+3$ bits. The [row
pass](URMFeedRow.lean) then reads activity and coverage and
[restores both sides](URMFeedRestore.lean) of the head, including
any unread suffix and vacated cells. For parameters $(k,j)$ on
the second row, inspection including compatibility costs at most
$$
186b+17+11(n+m+k+j+6)\le 318b+83
$$
on valid rows. The [sum over the decoded tree](URMFeedTree.lean)
is at most $D S_b^2(318b+83)$ for $D$ nodes and at most $S_b$
states per table. It also fits five times the compatibility sum.

For the full payload, a [fork and the earlier halving procedure](URMRosterDimensions.lean)
take the unary parameter $t$ with its stop and make clocks of
lengths $b$ and $w=\lfloor\log_2(7b+1)\rfloor+1$. The [timer](URMFeedClock.lean)
reads the occurrence count from the reversed header. A [scan](URMFeedStride.lean)
writes $2+w$ marks per slot and $1+3w$ per occurrence, restoring
all three input heads. For $W=b(2+w)+m(1+3w)$ payload bits, the
[reader](URMFeedLoad.lean) takes at most $86W+11(3b+m+3)+67$ units
including header, timer and [one return](URMFeedCollect.lean) of
the combined header and payload. The [two filter paths](URMRosterLoaded.lean)
use the returned words on the fixed ports. Insertion needs one
such load and a join needs two, after inspection of the pair.

The [table pass](URMFeedPass.lean) restores the marker on each
deposited key for two units. At a [join](URMFeedNest.lean) an
outer return pass holds one left key during a full right round
trip. The next iteration receives the returned right table and
slot tape. The [client](URMRosterSchedule.lean) gets the payloads
and cached bit in nested right-fold order. Both tables and any
suffixes are restored. The [pass sums](URMRosterPassCost.lean)
charge four units per pair for both marker writes. The [tree
bound](URMRosterRoute.lean) uses the earlier frame charge for the
round trips and includes the marker writes with the new groups.

The [serial filters](URMRosterAdmission.lean) take aligned lists
of grouped records. Each position supplies an enable bit and
a test result, even if disabled. The [two-bit interpreter](URMRosterStep.lean)
rejects a missing result and otherwise accumulates the conjunction
of all enabled tests. The [writer and interpreter](URMRosterMask.lean)
add 13 units per position and two per fold to the tests.

For a proposal of width $d$, the [density pass](URMRosterDensity.lean)
counts enabled ranks strictly below each target. Each [comparison
bit](URMRosterPulse.lean), including a zero, drives a full addition
on a $(d+1)$-bit counter. With $h$ positions the count cannot
wrap when $h<2^d$. The [side pass](URMRosterSide.lean) compares
the old and proposed weak orders on every ordered pair of $\ell$
positions, with old width $w$. Both sides of a join use the left
activity mask for the two nested folds. The tested child's own
activity bits mask its old comparison. The charges are
$$
R(h,d)=h\bigl(h(96d+57)+54d+54\bigr)+2,\qquad
S(\ell,w,d)=\ell\bigl(\ell(59(w+d)+62)+15\bigr)+2 .
$$
Insertion costs $R+S+1$. A [join](URMRosterPacked.lean) costs
$R+S_L+S_R+8$ per proposal, including one push and one pop of the
cached compatibility bit. Each charge fits 32 times the corresponding
circuit price. The [raw writer](URMRosterSpool.lean) receives
the same admitted tape with unchanged traffic and control counts.

### From an input prefix to an admitted tape (PARTIAL, Lean UNVERIFIED)

Give the [splitter](URMSlotMachine.lean) one extra prefix
$1^t0$ on the old named input $x$. It writes an isolated tag
and two tapes of $b=t+1$ marks in [five actions per bit](URMSlotPrefix.lean),
costing $10b$ and adding $3b$ cells. The consumed prefix stays
in reverse on the vacated side of the source, in front of any
earlier stale cells. The [decoder](URMSlotNamed.lean) gets $x$
and still takes its typed dimensions. The [postorder sweep](URMSlotSweep.lean)
threads the same pair of slot tapes through every insertion and
join. A [nested scan](URMSlotTables.lean) reuses the right tape
for every left key. Even when there are no groups the two raw
passes on a leaf [cover the split](URMSlotBudget.lean).

The [new filter](URMAlignAuto.lean) takes the bag size, the
delivered payloads and, on a join, the cached compatibility bit.
To recover $m$, [copy the payload](URMAlignMeter.lean), save its
$b$ activity bits in reverse and discard another $b(1+w)$ bits.
Only length matters at this cut. Count the remaining bits in
[strides](URMAlignCount.lean) of $1+3w$. Process both children.
For $q=m+1$ at insertion and $q=m+j$ with $j$ occurrences on
the right at a join, [extend the left mask](URMAlignStart.lean)
with $q$ true entries for the counter.

On every proposal the [reader](URMAlignChild.lean) preserves
the payload, fans the activity to three masks and skips the
$b+2mw+m$ coverage, endpoint and sign bits. It reads all $b+m$
old ranks. The [packet router](URMOfferPorts.lean) reads the bag,
optional new pin and two occurrence blocks. For $h=b+q$ words
of width $d$ it charges $h(25d+5)+4$. Density sees all positions.
Each restriction sees the bag and its own occurrences. In
[assembling the records](URMAlignMerge.lean), use the left
mask for both folds and the tested child's own mask for the
old comparison. This applies even to incompatible children.

The [packet loop](URMOfferFilter.lean) [forks the fetched
bits](URMOfferCommit.lean) for $18hd+3$. Test one copy. Turn
the other twice and push a marker on success for $10hd+4$,
or empty it for $3hd+1$ on failure. The tally reserves the
longer path on every proposal.
The [filter equalities](URMAlignFilter.lean) preserve admitted
bits, traffic and control counts, adding work to the gate field.
The [execution](URMAlignRun.lean) returns the reference nested
folds to any consumer of the admitted tapes, along with the
prefix, delivery and complete filter charges. A [local writer
comparison](URMAlignSpool.lean) uses the same typed trial
context as before. The consumer's own work is separate.

The [tree sum](URMRosterTree.lean) includes rejected proposals
and occupied insertion slots. [Loads and tests](URMRosterLoadFee.lean)
fit 132 times the old group price. Add 43 for [dimensions and
markers](URMRosterDimensions.lean), 16 for [measurement and
seeding](URMAlignSetup.lean), 32 for [routing](URMAlignPrice.lean)
including the fork and both possible exits,
and one for the original bank and gate charge. The [group
factor](URMAlignCost.lean) remains 224. The [named estimate](URMDecisionAdmission.lean)
retains the original account, separate compatibility, prefix
setup and packed inspection. Its factor is
$1+34+(1+5\cdot34+224)=430\le21^2$. Two amplifications add ten
to the degree for measured work.

### Storage in the table sweep (PARTIAL, Lean UNVERIFIED)

A [marked load](URMPeakClock.lean) needs at most
$2H+b+3w+5W$ additional cells beyond the source and two dimension
heads, with $H=n+m+3$. This counts stale cells, both tag scans,
clock construction, the field reader and its return. For
$K=11b+2+10bw$ and $S_b=(4b+2)^{15b+2}$, put
$$
F=2+S_b(K+1)+2b+K^2+14K,\qquad U=7(K+1)+2b+4w .
$$
The [frame allowance](URMPeakTrip.lean) $F$ includes the
[copy interfaces](URMPeakFrame.lean) and slots. The [load
allowance](URMPeakServe.lean) $U$ retains a delivered word.
A [nested pass](URMPeakNest.lean) allows both sides and the
compatibility bit. Retain every packed table from $D$ nodes,
each with at most $r$ suffix bits, and let $f$ be the initial
stale input. The [selected observations](URMPeakNamed.lean)
over setup and the [whole tree](URMPeakTree.lean) fit
$$
|x|+|f|+D(1+S_b(K+1)+r)+4b+2(r+F+U)+1 .
$$
[Separating](URMPeakGrowth.lean) $|f|+(D+2)r$ leaves a bound
of the same form as measured work. The [solver](URMDecisionSolver.lean)
takes the larger of the work and space degrees. The [sweep
statement](URMDecisionSweep.lean) uses the same supplied tables
for both conclusions.

The revised [dimension observation](URMInsideSetup.lean) keeps
the marked sources during setup. It reserves $39b+6$ other cells,
including [spent quotient bits](URMInsideDims.lean). A separate
[inspection observation](URMInsidePair.lean) retains the width
fork, both routes and the compatibility circuit during both
loads. For good rows the slack in each $U$ pays for its header
and $18b$ cells. Both observations fit the displayed estimate.
This takes a maximum across setup and later phases. It does
not establish reuse of all scratch between them.

### From the prefixed input to the writer (PARTIAL, Lean UNVERIFIED)

The [direct run](URMDirectInput.lean) takes the prefixed input
and typed dimensions. It builds the tables itself. The prefix
split supplies the parameter, two slot tapes and the actual
decoder suffix. A [postorder traversal](URMDirectTree.lean)
uses a single writer bank per node. At the end of each node
[settle the bank](URMDirectClose.lean) into the archive and
the raw pile. Run the renewed first slot tape through the pile
and insertion probes to obtain the next packed table.

A [return scan](URMDirectBack.lean) gives the callback the
deposited key with an erased validity proof. Recover the
[typed trial state](URMDirectKey.lean) by reading that key.
The [second pass](URMDirectTrip.lean) returns the actual
restored table and slot tape. At a join, [nest the right
scan](URMDirectPair.lean) once for each left key, retaining
the enclosing group even when the right table is empty.

- At insertion and join, stamp the deposited bits, [run the
  filters](URMDirectServe.lean) and [pop their actual output](URMDirectPop.lean)
  into the trial loop. Measurement and proposal routing now
  [reuse the source and two reversal heads](URMReloadPorts.lean)
  within a group, carrying their stale bits through success,
  failure and termination. The fork already charged at $18W+3$
  fits the source plus $3W$ cells. The [sweep equality](URMReloadSweep.lean)
  preserves the earlier complete tally.
- At an [edge](URMWireEdge.lean) use two unary slot tags to
  test original masks and read the two ranks, including equal
  slots. Fork the tags and use the payload returned by take for
  skip. At a [forget node](URMWireForget.lean) clear the two
  selected mask bits. The [serial guard costs](URMWireCost.lean)
  are at most $234W+105$ per edge pair and $80W+27$ per forget.
  For the direct pass, [refresh](URMDirectTags.lean) the saved
  field of length $T$ at every row. Carry both reversal heads
  and the restored source into the next call. This outer fork
  costs $18T+3$ and uses at most $4T$ cells at any fork pause.
  The [inclusive bounds](URMWireTree.lean) are $252W+108$ per
  edge pair and $89W+30$ per forget. Both fit two frame payments.
  The [continuations](URMWireSpool.lean) still use typed values.

A join [parks](URMDirectPark.lean) its completed left table
in reverse row order above a fresh stop on a shared bit stack.
The right subtree returns this stack. Reading to the first
stop restores the left table in order and exposes the original
suffix. For a path with at most $d$ right descents at joins,
the [maximum live waiting length](URMDirectTrail.lean) at calls
and returns is bounded by the incoming length plus
$d(1+S_b(K+1))$. This counts only the waiting bits.

The [direct storage observation](URMDirectObserve.lean) uses that
returned maximum with the reader samples on the tables determined
by the decoded tree. Include a [frame scan](URMDirectSpace.lean)
through key delivery at edge or forget. Also take the maximum
with [both waiting transfers](URMDirectMoves.lean) retaining
the input and parameter. The outward pass writes over the old
stack. The return pass keeps the finished right table live.
With the spare slot tape these fit the same active allowance
above the old stack. The estimate is
$$
 |x|+|f|+d(1+S_b(K+1))+4b+2(F+U)+1 .
$$
Since $d\le D$, the same space degree works without a supplied
table family. This is a separate observation. It excludes the
working storage of the matching guards.

The [archive equality](URMDirectArchive.lean) includes writer
work. The [named result](URMDecisionDirect.lean) agrees with
the earlier linked program, guard, unread tail and writer
charge. One frame account covers the earlier scans and guards
alongside the admission allowance. [Another](URMDirectBudget.lean)
covers the actual edge and forget scans and raw collection.
[Two more](URMDirectDelay.lean) cover the waiting stack.
One account is already in the earlier estimate. The
[combined run](URMDecisionThrough.lean) sends the linked
streams to the six transfers and includes a grouped handoff
transition. Its factor is $1+34+(395+3)=433$.

### Controlling descent and return (PARTIAL, Lean UNVERIFIED)

The [controller](URMDirectControl.lean) reads the actual slotted
preorder bits returned by the allocator. Its bit stack has
five codes in pop order. `00` stops, `01` parks a left result
and descends right, `10` merges, `110` returns an edge and
`111d` returns an insertion or a forget. The last two recover
[marked fields](URMDirectSave.lean) saved before descent. An
edge saves both slots together, then both endpoint words. A
unary clock of length $v=\lfloor\log_2 q\rfloor+1$ for $q>0$
($v=1$ at zero) travels out and back, once per word.

The [prefix calculation](URMDirectPrefix.lean) restores an
arbitrary caller stack and leaves the exact suffix. Including
the final stop takes $2N$ dispatches for $N$ nodes. The
[callbacks](URMDirectCallbacks.lean) write the arities, park
and recover the tables and run the layers on the returned
fields. The [result](URMDirectReturn.lean) includes the actual
packed rows, writer charge, traversal bill and restored slot
tapes. The [linker](URMDirectControlled.lean) receives the
same archive output and reads the dense data at that suffix.

The [smaller steps](URMDirectFine.lean) charge at most 15 local
units apiece, excluding client operations. Field delivery can
spend credit from earlier steps. They [agree](URMDirectFineResult.lean)
with the dispatch result and charge. Count four to seed the
stop, six to remove it, six per leaf, 26 per join, $14T+34$
per single tag and $14T+38v+33$ per edge with $T$ tag bits.
Even the partial meter at an arbitrary pause fits 19 times
the slotted outline length. At [every pause](URMDirectFineSpace.lean)
the stack, partial fields, two clock sides and three credits
per unread bit fit $2+3I+v$ with $I$ the entire slotted input
length. The field reserves pay for the pending return codes.

At each writer close [count](URMDirectSettlement.lean) the
incoming archive, five bank tapes, both sealed bodies, both
archive outputs and the plain pile. The [largest such sum](URMDirectSettlementInput.lean)
fits the released writer charge. The [five transfers](URMDirectSettlementChain.lean)
pass seven heads along, including stale cells. At each marker
boundary add the seven incoming free lengths to the local
bound.

### Reusing the writer and preparing the input (PARTIAL, Lean UNVERIFIED)

The [writer path](URMDirectEmitPath.lean) starts with five
stops on the returned free sides. It follows the [nested
group calls](URMDirectEmitGroups.lean) and reuses the empty
plain head for [both field turns](URMDirectEmitFields.lean).
A row of key and seed lengths $x,y$ costs $17x+13y+18$,
including the raw pile writes and marks. Opening a group
costs two, and [closing it](URMDirectEmitPass.lean) after $i$
items costs $7i+9$. This work is already in the writer bill.

Let $A$ be the live archive length, $P$ its work and $F$
the sum of the seven free lengths. Starting with the archive
stop and free total $F_0$, [maintain](URMDirectCarry.lean)
$2A+F\le P+F_0$. An arity adds four bits for eight units.
The [close](URMDirectEmitClose.lean) uses the actual free
sides returned by the writes. At each row the [frame reader](URMFramePilePath.lean)
determines the key and unread suffix. Pop the marker and
each key bit onto the free side, preserving the total length.
The [complete read](URMFramePileRun.lean) agrees with the raw
collector including the insertion charges. After the last
stop the reversed pile begins the free side. This restores
the invariant for the next node. The bound $P+A+F_0$ on
the observations passes from [one child to the next](URMDirectCarryTree.lean).
The [last turn](URMDirectCarryRelease.lean) releases the
archive onto the same plain head. The released bill plus
$F_0$ covers these samples, counting idle heads at marker tests.

Given a parsed tree, the [slot writer](URMAllocationStack.lean)
visits the right subtree first at joins. It pushes each
[address](URMAllocationStamp.lean) as a zero followed by one
mark per miss, stopping at a hit or at exhaustion. This
produces the preorder outline above an arbitrary suffix.
For $G$ gates, $J$ probes, $Y$ output bits and $C$ address
calls the [charge](URMAllocationStackCost.lean) after parsing
is $G+4J+2Y+C$, with $C\le Y$. With incoming live and free
lengths $s,f$, the [pushes and current bus](URMAllocationStampTree.lean)
fit $s+\max(f,Y)+t+1$ cells.

Fork one mark per bit of the [supplied binary vertex count](URMDirectSetupClock.lean),
preserving the word. Its $v$ bits include one bit at zero.
The fork costs $18v+3$ and occupies at most $4v$ cells.
[Two reversals](URMDirectSetupTape.lean) put the outline on
the dense suffix of length $D$ for $10Y+2$ units and at most
$3Y+D$ cells on fresh tapes. The [expanded scan](URMDirectSetupRun.lean)
uses the resulting clock and tape. Link the returned archive
with the dense data at the returned suffix.

The [controlled run](URMDecisionController.lean) keeps the
handoff and counts $2N$ more dispatches beside the interpreter
count. Either walk halts with the same answer. Allocation,
local work and these dispatches add at most 22 times the
earlier bill, giving a factor $433+22=455$. The [prepared
run](URMDecisionSetup.lean) preserves both the answer and
the grouped count. Keeping the input reads, [setup](URMDirectSetup.lean)
adds $3J+2Y+C+9Y+2+18v+3$ above the old allocation.
The [solver](URMDecisionSolver.lean) uses the earlier joint
ceiling $K$ for allocation and input length. Since $v\le K+1$,
[ten more degrees](URMDecisionCombined.lean) still cover
$455K+12K+18(K+1)+5=485K+23$. Reserve allocation plus $t+1$,
both setup samples, the direct observation, the larger of
the live settlement sum and released writer bill, and the
larger controller sample. The space estimate adds the input
free length. Add $F_0$ separately for dirty writer heads.

### Reading named preorder on four heads (PARTIAL, Lean UNVERIFIED)

Start with the bare named bits of length $L$, free length $f$,
and separate heads of $t$ and $q$ markers, where $q$ counts
vertices. Let $b=t+1$ and $v=\lfloor\log_2 q\rfloor+1$, with
$v=1$ at zero. [Prepend](URMDirectSourceTag.lean) a stop
and the $t$ marks, then split. The original bits return
with free length $h=\max(f,b)$. [Fork and halve](URMDirectSourceBinary.lean)
the vertex marks, keeping one copy for fuel. In each
[halving pass](URMDirectSourceHalf.lean) charge three per read
through the stop and two per quotient mark, written just
after each pair. The [interior extent](URMDirectSourceHalfSpace.lean)
of the two heads grows by at most $\lfloor n/2\rfloor$ on
$n$ ones, starting with the quotient stop in place. Turn the
parity bits into the little-endian word, with a single zero
at zero.
[Both sources](URMDirectSource.lean) cost at most $64(t+q+1)$.
Their [sampled space](URMDirectSourceSpace.lean) fits
$L+f+2t+11q+5$.

Feed the split head to a [preorder scan](URMPreorderStep.lean).
It reads the header and names, emitting the header,
[slot addresses](URMPreorderBits.lean) and any edge words
onto a reversed outline. Emit each miss as a one and finish
each address with a zero. No address survives a descent.
A [bank](URMPreorderBank.lean) has $P=b(1+v)$ bits for
the flags and names. At a join save the current bank before
descending left. At a leaf restore the most recent saved bank
and resume on the unread input, or halt if the stack is empty.
The [prefix invariant](URMPreorderPrefix.lean) allows any
caller stack and suffix. The last leaf performs the return.
The [active bank](URMPreorderDevice.lean) has its own head.
Load a blank for $2P$ and pop, decode and rewrite all rows
for $5P$ per node, including the final blank.

Let $X,Y,D$ be the named prefix, outline and dense suffix
lengths. Write $U$ for the number of joins. After $N$ node
dispatches [turn](URMPreorderTurn.lean) the outline once
onto the spent input. With $G$ gates, $J$ probes and $C$
addresses, the [work through delivery](URMPreorderNamed.lean) is
$$
2X+N+G+4J+7Y+C+5UP+2P+5NP+1 .
$$
For initial saved free length $g$, let $r$ count the most
pending right siblings. It is zero at leaves, unchanged at
unary nodes and $\max(1+r_L,r_R)$ at joins. The [four heads](URMPreorderFile.lean)
peak at $P+Y+D+\max(X+h,Y)+\max(g,rP)$. This includes
overwritten and stale cells. Each [dispatch](URMPreorderTracks.lean)
pays for a [path of single-bit operations](URMPreorderMotion.lean)
on each head. [Pause independently](URMPreorderInterior.lean)
on the four paths. The next boundary covers these extents,
since no remaining push or pop can decrease them.

The [direct run](URMDirectFront.lean) forks the generated word
for the endpoint clock and starts the expanded controller.
The [linker](URMDirectFrontLink.lean) takes the resulting
archive and suffix. Either [walk](URMDecisionFront.lean) keeps
the answer and grouped count $j+2N$. The charge above includes
the $N$ allocator dispatches. Increase the common degree for
$K$ to cover $F=NP+P+(3P+2b+2v)$, including registers for
the old and new bank, serialization, two addresses and two
names. Above allocation $A=X+G+J+Y$, delivery adds at most
$7A+N+10F+1$. Including sources and clock gives at most
$619K+22$ work. The [source, split, allocator and clock samples](URMDirectFrontSpace.lean)
fit $28K+9+3f+g$. [Retain the earlier samples](URMDecisionFrontSpace.lean)
as well for $513K+32+4f+g$. The input appears four times.
The [solver](URMDecisionSolver.lean) still uses ten additional
degrees before external free lengths. Allow $F_0$ separately
for dirty writer heads.

### Two unary fields on the named file (PARTIAL, Lean UNVERIFIED)

The [input](URMHeaderInput.lean) starts with $1^q0\,1^t0\,x$
on one head. Here $x$ consists of $L$ named and dense bits.
Use free lengths $f,h,u,g$ on the input, spare, parity and
saved-bank heads respectively. The [first pass](URMHeaderPass.lean)
halves the leading field, pushing the quotient stop above the
destination's live suffix. Push the parity, then inspect the
quotient. A one [exchanges the two roles](URMHeaderLoop.lean).
A zero is popped and ends conversion. Starting with zero still
runs one pass. There is no fuel tape.

The [two suffixes](URMHeaderReuse.lean) stay on their respective
heads. After the first pass, every new quotient fits
in cells vacated by the preceding pass. The [elementary operations](URMHeaderPath.lean)
use a direction bit. They [realize the loop](URMHeaderRoute.lean)
and give a [bound for every reachable prefix](URMHeaderPrefix.lean).
Turn the reversed digits onto the spent spare head. For
$v=1+\lfloor\log_2 q\rfloor$ with $v=1$ at zero and $w$ set
bits in the count, the [cost](URMHeaderCost.lean) is
$8q-5w+13v+3\le21q+16$. Let
$H=\max(h,\lfloor q/2\rfloor+1,v)$ and $U'=\max(u,v)$.
The [three heads](URMHeaderPeak.lean) peak at $L+b+q+1+f+H+U'$,
where $b=t+1$. Fork the [actual binary word](URMHeaderWord.lean)
and split the input at the next zero. The [clocks](URMHeaderClocks.lean)
add $3b+3v$ cells, retaining their scratch.

The [allocator](URMPreorderStop.lean) stops at an empty return.
A [prefix induction](URMPreorderVisits.lean) certifies a header
for each of the $N$ dispatches. The [expanded controller](URMDirectFineStop.lean)
reaches its terminal phase without an input-length budget.
These [two scans](URMHeaderScan.lean) take no node count.
The [linker](URMHeaderLink.lean) still uses $N$. With the same
preorder notation as above, every [paid cut](URMHeaderFiles.lean)
fits the [setup peak](URMHeaderBound.lean) of
$$
P+Y+D+\max(X+b+q+1+f,Y)+\max(g,rP)+3b+H+U'+3v .
$$
The final outline turn attains this tape count. Registers are
additional. With the register allowance the peak fits
$14K+6+f+h+u+g$. [Keeping earlier observations](URMDecisionHeaderSpace.lean)
gives $500K+30+2f+h+u+g$. Both [walks](URMDecisionHeaderPrice.lean)
keep the same halt state and $j+2N$ grouped steps. The measured
work fits $479K+38$ since the diagonal dense records give
$N+6q\le L\le K$.

### Feeding the linker from a fifth tape (PARTIAL, Lean UNVERIFIED)

At each edge [share the two names](URMEndpointEvents.lean)
sent to the reversed outline with an [extra tape](URMEndpointTape.lean).
The grouped model assumes fan-out. With $s_E$ introductions
this writes $E=2vs_E\le X$ bits. [Pop](URMEndpointRead.lean)
one reversed record at a time, prepending the bits. Decode
the two words and prepend their pair. The [result](URMEndpointSupply.lean)
has the original preorder and orientation. Its [motion](URMEndpointPath.lean)
costs $4E$. Add $E$ for decoding and $s_E+1$ empty tests,
giving at most $6L+1$ units even at zero records.
The [two outputs](URMHeaderPairs.lean) now feed the controller
and the [linker](URMHeaderPairLink.lean) without extracting
pairs from the final label. The list itself remains typed.

Retain the spent tape for [exactly $E$ additional cells](URMHeaderPairPeak.lean)
at the setup peak and allow $2v$ bits for the field register.
The [paired walks](URMDecisionPairs.lean) preserve both halt
results. Their measured work fits $485K+39\le511K+38$
and their observation sum fits $503K+32+2f+h+u+g$.
[Three more degrees](URMDecisionHeaderDegree.lean)
suffice for this [route](URMDecisionHeader.lean) before external
free lengths. The [joint solver](URMDecisionSolver.lean) keeps
ten to cover the other routes.

### From a single file to the five columns (PARTIAL, Lean UNVERIFIED)

The [new route](URMDecisionBank.lean) starts from the same
$1^q0\,1^t0\,x$, weight marks and query. It needs neither a
supplied $N$ nor decoded pairs or dense rows at the linker.
The parameters $t,q,m,B$ still specify typed dimensions.

* [Tally](URMEdgeTapeCapture.lean) one mark per dispatch above
  a zero stop, including the final leaf. [Convert](URMNodeClock.lean)
  the tally and [latch](URMNodeRead.lean) the binary digits
  least significant first. The reversed register denotes $N$.
  This gives the archive its address size and $2N$ steps.
* At each edge [orient](URMEdgeTapeEvents.lean) the two name
  words and push their code onto the fifth tape. For each
  tag [scan](URMEdgeTapeProbe.lean) every code, accumulating
  the disjunction of the comparisons. Restore the source by
  [turning the scratch](URMEdgeTapeReturn.lean). A complete
  scan [uses at most $2E$ cells](URMEdgeTapeSpace.lean) for
  both tapes, including overwrites. The [first replacement](URMHeaderEdgeLink.lean)
  retains the earlier typed dense reader.
* The [next replacement](URMHeaderBankLink.lean) turns the
  actual dense suffix and pushes the generated pair tags.
  [Read](URMReverseBankRead.lean) the last remaining tag
  and payload in lockstep. Update [five columns](URMReverseBank.lean)
  directly. A hit admits the tag, socket and two mask bits.
  A miss admits the required bit to the outside column.
  This matches the order of the original right fold.
  [Both spent heads](URMReverseBankFold.lean) contain the
  corresponding forward streams. The [linker](URMReverseBankLink.lean)
  keeps the same serialized program and guard count.

Locally $H$ counts all unordered vertex pairs including loops.
The endpoint stream has $s_E$ records and $E=2vs_E$ bits.
[Disjoint fields](URMHeaderEdgePrice.lean) give $2N+E+6H\le L$.
For $\ell=\max(1,\lceil\log_2(N+1)\rceil)$, conversion and
readout cost $C_N=8N+17\ell+4-5\operatorname{popcount}(N)$.
The extra bill up to the [typed row route](URMDecisionStreamRun.lean)
is
$$
P_e=8E+2(N+1)+C_N+H(12E+3s_E+2).
$$
With $w=2v$, $p=\lfloor\log_2 m\rfloor+1+B+5$ (take the
logarithm as zero at zero), $T=Hw$, $D=Hp$ and
$A=m(w+p)+H-m$, the [reverse bank](URMReverseBankInput.lean)
adds $P_b=5T+8D+H+2+H(1+3A)+5vq$. This pays all displayed
gate counts even if the earlier price already allows for them.

Choose the common degree at least three. Then
$K\ge64(L+B+2)^3$. The [bank estimates](URMReverseBankBounds.lean)
place both $P_b$ and the [retained allowance](URMReverseBankSpace.lean)
$2T+2D+w+p+2A$ within $K$. [Both walks](URMDecisionBankRun.lean)
reach the same answer at $j+2N$ grouped steps. Adding
$P_e+P_b$ gives at most $497K+61$ measured units including
these steps. Keeping the earlier observations, the tally and
edge heads with registers, and the bank gives at most
$505K+37+2f+h+u+g$ cells. Three extra degrees suffice
for these bounds before external free lengths.

On the five heads alone one can [pause independently](URMReverseBankPauses.lean)
in the edge and row passes. With $a$ free cells behind the
dense file and a fresh destination, the [final heads](URMReverseBankPeak.lean)
attain $T+2D+a+E+\mathbf{1}_{H>0}E$. The scratch tape
remains empty if there are no tags. This is a local peak
and excludes registers, columns and the tag generator.

### Generating the tags from the header (PARTIAL, Lean UNVERIFIED)

The [width fork](URMFeedPair.lean) restores the vertex word.
[Read its $v$ bits](URMTagClockInput.lean) into a register,
leaving them on the free side. To test a count, add the
all-ones word without carry in. A carry out means that the
old count was positive and the low word is its predecessor.
The [two loops](URMTagClock.lean) use this test for every
iteration. Increment by adding zero with carry in.

Start at $x=0$ with count $q$. Each successful outer test
saves the predecessor and starts a [row](URMTagClockRow.lean)
with the old count and $y=x$. Each successful inner test
pushes $x,y$ and increments $y$. At row end, increment $x$
and resume with the saved count. This [writes](URMTagClockRows.lean)
the triangle, diagonal included, directly onto the tag head.
The [controller](URMTagClockControl.lean) needs four word
registers between decisions. [Every prefix](URMTagClockRoute.lean)
extends to the same halt after a total of $H+2q+1$ tests.
There are $H+q$ increments. The [linker](URMTagClockLink.lean)
uses the new stack without receiving an array of tags.
The [header wrapper](URMHeaderTagLink.lean) still uses $q$
to specify the word and guard widths.

Write $C=31v+10$ for one serial update. Compare with $P_b$,
which already pays $2T$ for writes and $5vq$ for generation.
The [increase](URMTagClockBounds.lean) is
$$
\Delta=3v+(C+1)(H+2q+1)+CH+(26v+10)q\le49R^2.
$$
Indeed $2H+3q+1\le R$ by the dense payload bound.
Each call uses [four tapes](URMTagClockAdder.lean) of lengths
$2v+1,v,2v+1,v$. [Combine](URMTagClockCuts.lean) their cuts
with the three node tapes, register and five bank and search
heads. The [maximum over independent pauses](URMTagClockPeak.lean)
on this [input](URMDecisionTagPeak.lean) is
$$
R_N+6v+2+T+2D+a+E+\mathbf{1}_{H>0}E.
$$
The final failed test uses the adder even if $H=0$.
Reserve another $10v$ bits for old and new counts and
endpoints and one pair buffer. Replacing the grouped array
in $R_b$ gives $R_b-T+16v+2\le2K$. The [two directions](URMDecisionTagRun.lean)
preserve the halt and $j+2N$ grouped steps. [Adding the charge](URMDecisionTags.lean)
gives work at most $498K+61$ including steps and a storage
sum of at most $506K+37+2f+h+u+g$.

### Moving the counts and endpoints one bit at a time (PARTIAL, Lean UNVERIFIED)

Let $W$ include the stale cells on the restored vertex head.
The [initial transfer](URMTagLoad.lean) uses the right endpoint
head to turn the vertex word onto the outer count. It then writes
the zero left endpoint. The inner count and scratch start empty.
Together with the tag head these are seven tapes.

Each [read or write](URMTagEvents.lean) includes a move.
To copy a word, [turn it](URMTagTransfer.lean) onto scratch,
then restore it and push the second copy during the same return.
To [emit](URMTagDouble.lean), make the second push during the
outward pass instead. Both operations cost $10v$. A [carry
sweep](URMTagRipple.lean) replaces a word in $13v+1$ units,
including the seed, five gates per bit and the return pass.
Only a decrement needs an extra carry test.

The [machine](URMTagMachine.lean) copies the remaining count
before testing it. A successful [outer step](URMTagOuter.lean)
copies the left endpoint too. Each [inner success](URMTagInner.lean)
emits two words and increments the right endpoint. A failure
clears both inner words before incrementing the left endpoint.
The final failed outer test still makes its copy.
The [complete cost](URMTagTriangle.lean) including the initial
$10v$ and all tag writes is
$$
P_{\rm tape}=33v+2+q(63v+5)+H(46v+3).
$$
Thus $P_{\rm tape}+S=2T+5vq+\Delta$ for
$S=v+9+q(30v+27)+H(20v+18)$.
The [bounded evaluator](URMTagDrive.lean) uses $(2^v+1)^2$
as an observation limit. It reaches the stop after $H+2q+1$
decisions without a short read. The [bank](URMTagTapesLink.lean)
uses the resulting stack directly. The [header link](URMHeaderTapesLink.lean)
preserves failure, and [both walks](URMDecisionTapes.lean)
keep the same halt and grouped steps. The new work plus $S$
fits the preceding work bound.

During generation the [maximum](URMTagTapesPeak.lean) is
$W+5v+T$. Every push into a blank cell adds one. The first
outer copy fills the scratch and inner heads even at $q=0$.
Keep all six other heads after passing the tag head to the
bank. With the [allowed pauses](URMTagTapesCuts.lean) in the
node, generation, row and edge phases, the [fourteen final
heads and node register](URMTagTapesRetained.lean) attain
$$
R_N+W+5v+T+2D+a+E+\mathbf{1}_{H>0}E.
$$
The tally and bank projections allow independent pauses.
This local calculation excludes the external event log, evaluator
recursion and construction of the width-specific control.
Global peak space and full bit time remain open.

### Sharing the header input with the bank (PARTIAL, Lean UNVERIFIED)

The [controller](URMDirectFineReads.lean) consumes zero to
three bits on a successful move. Its existing charge pays
two units per bit. Split a valid run at any pause, even
after it has stopped. If the outline $y$ splits as $a_1a_2$
at that pause, the [input head](URMDirectFineInput.lean) has
live side $a_2d$ and free side $a_1^{\rm rev}l'$ for dense
suffix $d$ and initial free side $l'$. The two portions of
the run pay separately for moving $a_1$ and $a_2$.

The [allocator](URMHeaderHandoff.lean) turns the reversed
outline onto the consumed tree cells in forward order.
Write $X,Y$ for the lengths of the named tree and outline.
The turn leaves $l'$ by dropping $Y$ cells from the front
of the old free side, or all of it if it is shorter. Thus
the [named scan](URMHeaderHandoffNamed.lean) delivers $d$
with a free side of length $Z=\max(X+b+q+1+f,Y)$.
The bank's first turn reads only the live side. Carrying
those cells through the link preserves its output and cost.

The [setup maximum](URMHeaderShared.lean) $F_*$ already
includes $W$ and $D+Z$. Keep all other setup files during
admission. The [combined cuts](URMHeaderBankCuts.lean)
include the tally and edge capture during setup, a moving
input head during the scan, then the fourteen heads with
the node register. The [last cut](URMDecisionSharedPeak.lean)
attains their maximum
$$
F_*+J_*,\qquad J_*=R_N+5v+T+D+E+\mathbf{1}_{H>0}E.
$$
The bank needs one further dense copy. The [space bound](URMDecisionSharedRoom.lean)
including preorder registers and column allowances is
$10K+13+f+h+u+g$ under the earlier size, allocation, file
and tag bounds. [Both walks](URMDecisionTagRun.lean)
carry this estimate alongside the older sum over a larger
set of observations.

### Movement and retention of the controller tapes (PARTIAL, Lean UNVERIFIED)

Keep [five heads](URMDirectFineHeads.lean) beside the moving
input. The stack stores pending returns. Two clocks exchange
roles between words. The slots and names use separate heads,
so the switch from restoring names to restoring slots moves no
field. At issue the controller reads each delivered field to
exhaustion. A join return pops two bits and writes two more.
The price is two per read or write, including on old cells.

The [step account](URMDirectFineEdits.lean) distinguishes
physical cost $m$ from the old fee $p$. Write $s$ for the
stack length, $a$ for the sum of the two field lengths and $x$
for the unread length. The work credit in half units is
$C=s+4a+\alpha$. The [space potential](URMDirectFineCapacity.lean)
is $U=9x+4s+8a+\beta$.

| Phase | $\alpha$ | $\beta$ |
|---|---:|---:|
| Single tag | 4 | 15 |
| First edge tag | 2 | 14 |
| Second edge tag | 2 | 15 |
| Either word | 1 | 12 |
| Done | 2 | 0 |
| All other phases | 0 | 0 |

The inequalities are $2m+C'\le 2p+C$ and $U'\le U$. For
example, restoring one field bit costs six now and two at issue.
The two popped stack bits release the unit beyond the fee of
seven. The initial and terminal credits both equal two.
The [complete replay](URMDirectFineReplay.lean) starts with
the supplied unary clock. Including the two initial stop
writes, the six heads together fit the old charge of at most
$19Y$. At a boundary the [six remaining paths](URMDirectFineCuts.lean)
sum to the remaining physical cost.

A pop keeps the old extent. A push consumes a free cell before
growing the tape. Because an edit pops before pushing, its
final extent is the maximum of the old extent and the new live
length. At least $D$ input bits remain, so $4s+8a\le8+9Y$.
Each clock side holds at most $v$ bits. The five retained
extents sum to $R_c$ with $2R_c\le8+9Y+4v$, even if the
individual live maxima occur at different steps. The final
positions attain $F_*+J_*+R_c$ over the independent cuts.
By $Y\le K$, $v\le q+1$ and $6q+1\le K$ this gives
$2R_c\le10K+11$, hence $R_c\le5K+5$.
The [combined estimate](URMDecisionControllerBank.lean)
including registers is $15K+18+f+h+u+g$ on either index walk.
It excludes callback work after delivery, client storage and
circuit interiors. The global peak and full bit time remain open.

### Selector actions and storage inside a solve (PARTIAL, Lean UNVERIFIED)

Return to the file notation, with $m$ edges, bank length $A=md$,
socket width $d$, cell width $c$ and $r$ instruction blocks.
The [elementary selector](URMRelaySelect.lean) expands the grouped
path into [individual head operations and gates](URMRelayExpand.lean),
preserving the final heads and work. A selection on $s$ bits for
rows of width $e$ takes at most $s(32e+9)+3$ actions. Each
[block](URMRelayBlock.lean) scans the bank three times and the
registers twice. The terminal pin scans each file once. Starting
with $j$ registers, these passes visit $v=(2r+1)j+r^2$ register
rows. The [action count](URMRelaySolve.lean) therefore fits
$$
32\bigl((3r+1)A+vc\bigr)+9\bigl((3r+1)m+v\bigr)+15r+6 .
$$
For $j=0$ the storage bill of the same solve covers these actions.
The sum for any $m+1$ banks fits the session price after successful
screening. Rejection makes no calls.

For a solve of $r$ blocks let $j$ count the completed blocks.
Write $T$ for the program length and put $F_j=2(A+jc)+5(d+c)$,
$P_j=c+m+j$, $U=m+2A+6d$ and $V_j=j+2jc+6c$.
Take independent pauses in all seven [instruction fields](URMSpanReader.lean)
and all five [selectors](URMSpanPicks.lean), including pauses
[inside elementary runs](URMRelaySpace.lean). Even counting the
cursor and file heads again on each pass, the additional space is
at most $7T+5(2+2P_j)+3U+2V_j$. The three terminal fields and two
selectors add at most $3T+5P_r+U+V_r$ at the last boundary.
Including the incoming boundary, [both bounds](URMSpanInterior.lean)
fit the earlier reserve with
$$
H=F_r+T+c+m+2r+d+7T+5(2+2P_r)+3U+2V_r .
$$
A solve may [retain](URMSpanRetain.lean) every such observation
plus the released answer and files for at most $(r+2)H$ cells.
Set $H=0$ on rejection. The [session estimate](URMRoomReserve.lean)
bounds $(m+1)H$ by the session price. On acceptance $r+2\le H$,
so the [named solver](URMDecisionSolver.lean) allows all these
observations across both the opening and exclusion calls within
the square of that price.

The full bit-time proof remains **written only**. These estimates
cover the specified heads. Global peak storage remains open.
The storage observer uses supplied tables. Direct production
assumes typed dimensions and layouts. The single-file route
requires the stated unary encoding, weight-width marks and the
query data. Implementing the grouped bank decoder, comparisons
and switches, and scheduling their wires remain open. Typed label stacks, other field decoding,
the older linkers' decoded lists and trial continuations remain.
The earlier bank uses grouped tags. Both banks assume fixed
column layouts and typed use of the recovered node count. The estimates omit
parts of frame transfers,
guard and filter scratch, the interior of the plain pile
consumer, routing of copies and the remaining call stacks.
A unit per candidate visit leaves work unmeasured. Other open costs include
other field transfers, physical access to other stacks and remaining reader buffers,
routing dimension words to writers, generating the port layouts
and controllers, other list and call stack operations, constructing circuits for decoded dimensions,
wiring and fan-out. Other loops, routing inputs, local values,
remaining constant banks, variable-length transfers and storage
also need bit implementations and bounds.
The [TeX](../../../preprints/general-urm-treewidth/paper.tex)
includes the stack writer, scratch tapes, waiting tape, local job
stacks, insertion tape, terminal scan, child attachment, streaming
field passes, direct table transfers, port selection and delivery,
serial table counters, width generation, forward evaluation,
serial arithmetic, conditioned banks, packed field scans,
indexing, the full-plan sign comparison, generated row transfers
and instruction count recovery, followed by input-derived timers,
marker moves, storage bounds at instruction boundaries, six
delivery traces, the raw word session, persistent file access,
selector control, elementary multiplication and paired passes,
the four-head field scan, all four charges through the outer
interpreter, elementary transfers, file capacity under reuse and
the generated join test. It now covers marked row inspection,
serial admission, reuse of slot tapes, recovery and alignment
of the fields, the filtered sweep and selected storage with
all supplied tables retained. It also describes the direct
producer, waiting transfers, guard reloads, return controller,
writer settlements, nested writer reuse, slot output, clock
setup, marker sources, the four-head scan, pauses within
bank transfers, the two-field file and combined observations.
The [PDF](../../../preprints/general-urm-treewidth/paper.pdf) was rebuilt on nibbles on 30 December 2026 with the column reader, numbered plans and endpoint scan.

### Finite checks

The [controller replay](urm-control-audit.py) compared 9,252
synthetic traversals, then drove the producer on 13 fixtures
and the two walks on nine named inputs. The [step comparison](urm-fine-audit.py)
matched the callback sequence, suffix and bill over 621,000
synthetic steps and 1,206 steps on the 13 allocated inputs.
The latter used 258 dispatches, 9,960 local units and 9,522
allocation units. Another 137,214 units covered 1,788 outer
tag forks. Including those four additions brings the producer
sample below to 8,065,423,542 units before expanding setup.

The [slot writer](urm-stamp-audit.py) matched 122,640 address
cases and 166 tree translations, including four joins and
60 reused holes. The [setup replay](urm-setup-audit.py)
checked 29,760 placements and 617 vertex counts. On the 13
fixtures, 132 address calls took 264 probes. The writer
added 2,376 units. Replacing the 726 output units by 7,286
for the turns and adding 561 for the clock gives 19,019
for setup and 8,065,433,039 overall. On the nine named
builds the same passes took 8,957 setup units and left the
answers and exclusion probes unchanged.

The [marker replay](urm-source-audit.py) compared 17,577
prefix placements and splits, including 17,298 with stale
cells. It checked 267 counts through 2,049 in 1,907 halving
passes. The [halving replay](urm-halving-audit.py) checked
57,411 passes including 57,156 with stale cells. It followed
540,891 reads and 228,228 writes, reusing 110,298 cells.
The [four-head replay](urm-preorder-audit.py) checked
1,023 address buses and 166 normalized trees. A further
1,944 cases covered 7,290 joins with up to eight pending
siblings. All 2,673 nested saves in this set changed the
bank. The peak formula matched in every case, including
1,728 with stale cells.

On the 13 fixtures the one-turn run used 22,316 units for
delivery, including 6,526 for the active bank, plus 1,997 for
the sources and 561 for the clock. Replacing the earlier
19,019 by 24,874 gives 8,065,438,894 overall. On nine named
builds setup became $10{,}301+1{,}238+387=11{,}926$. The
four heads peaked at 388 and 222 cells respectively. The
largest sums including sources, split, registers and clock
were 1,001 and 599 cells. Eleven
rank and unrank round trips, 40 exclusion probes and four
rejections agreed with enumeration. These finite comparisons
share the earlier Python circuits and interpreter.

The [single-file check](urm-header-audit.py) exercised 23,136
conversions, including 1,344 zero counts and 22,779 cases with
old cells. The 76,560 passes made 53,424 direction changes.
Of 584,208 pushes, 424,168 reused cells. Conversion cost
4,649,760 units. The 13 fixtures and nine builds took 23,513
and 11,122 setup units respectively. Their retained setup tapes
peaked at 413 and 250 cells, or 461 and 284 including registers.
Both sets passed the stopping checks. The answers, probes and
rejections again agreed with enumeration on the nine builds.

The [endpoint replay](urm-endpoint-audit.py) recovered 550
pairs from 3,612 bits on 166 trees. The meter charged 18,776
units, with at most 160 tape cells. The same replay substituted
the decoded pairs in all 13 fixtures and nine builds, adding
637 and 362 units respectively. The five allocator heads
peaked at 413 and 241 cells. The 26 requests still agreed with
enumeration.

The [tally and search replay](urm-streamed-mark-audit.py)
tested 38 count boundaries through 4,097, 90 synthetic columns
and 279 dirty scratch cases. On 166 trees it counted 2,188
dispatches and compared 2,468 tags against 550 captured codes
in 18,054 comparisons. It scanned 153,096 bits, reusing
149,484 scratch cells. The [reverse bank](urm-reverse-bank-audit.py)
matched the grouped layout in 830 cases. The 166 trees used
generated payloads. All 13 fixtures and nine named builds used
their own dense suffixes. The latter sets added 41,134 and
19,114 units respectively for the tally, comparisons and bank
combined. All 26 named requests again agreed with enumeration.
The five heads peaked at 7,052 cells on the 166 trees, 408
on the fixtures and 224 on the builds. On 20 separate tests
with nonempty edge tapes and no tags, scratch stayed empty.
These finite checks share the switches and interpreter.

The [serial generator replay](urm-tag-clock-audit.py) used
the restored vertex word on the 13 fixtures and nine builds.
It added 26,097 and 17,194 units to the respective totals
above. All 26 requests agreed with enumeration again.
Combining the twelve heads and node register on each input
gave maxima of 465 and 273 cells. The 166 trees used separately
converted counts and peaked at 7,174 cells. The replay also
checked 66,296 tags near binary boundaries through 129 vertices
and 10,920 positive-width additions through six bits.
Of 393,216 writes to the four adder tapes, 393,078 reused cells.

The [seven-head replay](urm-tag-tapes-audit.py) checked
128,816 pairs on 257 word inputs through 129 vertices.
It also passed the same 642 synthetic cases and 20 empty
tag tests. On the 166 normalized trees, 13 fixtures and
nine builds the generator used 580,220, 17,431 and 11,596
units respectively, saving 312,424, 10,010 and 6,493.
The fourteen heads with the node register peaked at 7,176,
463 and 271 cells. These maxima include the vertex head and
its free cells. All 26 requests agreed with enumeration
using the shared switches and interpreter.

The [controller replay](urm-fine-audit.py) checked both
the consumed prefix and the five other heads on 621,000
synthetic steps. The six heads used 4,465,584 motion units
against 4,952,232 charged. On 18,504 steps motion exceeded
the individual fee. The two potential inequalities held
throughout, including on the longest observed drain.
The [handoff replay](urm-header-bank-audit.py) retained
the actual free cells from the allocator. It compared the
result and bank work against an independent copy of the
same input with an empty free side. The joint peaks include
the node register and exclude the extra register allowances.

| Inputs | Outline bits | Turns needing growth | Setup | Setup and bank | With five heads | Motion | Charged |
|---|---:|---:|---:|---:|---:|---:|---:|
| 166 normalized trees | 15,184 | 51 | 3,598 | 8,164 | 8,959 | 198,616 | 219,586 |
| 13 fixtures | 726 | 2 | 413 | 723 | 850 | 8,868 | 9,960 |
| 9 named builds | 388 | 1 | 250 | 448 | 522 | 4,612 | 5,249 |

The two work columns sum controller costs. The space columns
take maxima after adding the retained cells on each input.
For example, the largest fixture controller used 188 cells,
but the joint maximum was only 850, below $723+188$.

All 26 named requests agreed with enumeration, with four
rejections and eleven round trips. The switches and interpreter
are shared. A [size check](urm-shared-room-audit.py) covered
65,610 tuples split equally among growth, exact fit and
unused cells after the turn.

The [settlement replay](urm-settlement-audit.py) exercised 837
double joins and 4,185 closes. It compared five transfers per
close with seven heads carrying nonempty free sides on some
tapes. The 13 fixtures gave 237,808 marker tests with 1,755
writes into stale cells. On those fixtures the largest
waiting transfer observation was 3,048 cells and the largest
settlement sum was 470,009. These are separate measurements.

The [reuse replay](urm-carry-audit.py) compared loading a
completed bank with nested writes using either a separate
temporary or the plain head. All piles, descriptions and
bills agreed on 8,192 synthetic trees and the 13 fixtures.
On the latter, switching to nested writes changed stale item
lists at 80 closes. Sharing the temporary changed stale plain
lists at 48. The shared version reused 289,597 cells during
field writes, 58,805 during settlement and 26,622 at release.
The largest sampled extent of all seven heads was 306,557.
The frame reader consumed all 81,499 pile bits, including
2,042 row markers and 129 stops. Every pop preserved extent.

The [direct replay](urm-direct-audit.py) built all 129 tables
on 13 fixtures before comparing with the older producer. All
79,774 packed bits and 152,043 description bits agreed. The
replay popped 461 admitted packets, handled 669 empty groups
and made 81,978 insertion probes. Eight waiting-stack passes
cost 895,618 units, with a maximum of 439 live waiting bits.
Another 567 nested cases tested nonempty suffixes and empty
tables. The modeled direct total including writer work was
8,065,266,588. The replay shares framing, circuit, trial and
normalization routines.

A [combined replay](urm-through-audit.py) passed the direct
descriptions to the tape linker on nine named inputs. The 22
accepted walks matched enumeration in both directions, including
all 40 probes. Four requests were rejected. Each fixture used
the same linked streams for its requests.

The [reuse check](urm-reload-audit.py) ran 66,382 forks on 570
sources, including 65,812 repeat uses. The [guard replay](urm-wire-audit.py)
checked 8,544 synthetic groups and 1,788 producer groups.
The [additional storage checks](urm-inside-audit.py) covered 355
dimension setups and 215 compatibility circuits on the fixtures.
The largest selected observation with all tables retained remained
46,838 cells. All these checks concern finite models.

The [prefix replay](urm-slot-supply-audit.py) accepted 2,029
complete inputs and rejected 23 truncations. On the 13 producer
trees it passed the suffix to the [vertex name
translator](urm-allocation-audit.py). All 726 slotted outline
bits matched the reference and the 1,218 dense bits survived
unchanged. Excluding translation, setup and delivery cost
18,027,756. The [packet replay](urm-offer-audit.py) checked
13,071 synthetic packets and all 925,763 producer proposal bits.
The [combined filter](urm-align-audit.py) matched all 38,541
verdicts and the accepted pop order, including 2,350 join visits
with different masks. Its 1,600 synthetic cases included 650
with different masks. The full modeled sweep totaled 1,497,854,347
units, including 336,516 for measurement and seeding, 112,810,611
for routing and 26,191,151 reserved for the packet fork and
write or discard path. The latter used 19,664,029 units. This
replay checks every output stack against the earlier pop loop
and shares the producer,
bank and word cost routines. The [storage replay](urm-peak-audit.py)
checked 48 producer schedules and 570 loads. With four suffix
bits per packed table the largest selected tree sample was
46,838 cells. These are finite model checks.

The [price check](urm-align-bound-audit.py) expands budget
minus cost over the integers. It splits each slot or occurrence
count into zero or one plus a nonnegative variable. In all 12
insertion and join cases, the 156 differences had nonnegative
coefficients, including the complete group bound with at least
one visit. This checks the formulas separately from the programs.

The [marked row replay](urm-feed-audit.py) inspected 215 pairs
at four joins, restoring the tagged heads and generating the clock
for a total of 136,129 units including compatibility. The [full
reader](urm-feed-load-audit.py) restored 392 synthetic rows and
570 producer rows. The 69 table round trips made 752 frame calls
and restored the tables and suffixes. The loads delivered 14,426
payload bits for 637,890 units, plus 157,063 for generating both
dimensions and 1,140 for the marker writes.
The [serial
admission replay](urm-roster-audit.py) checked 32,764 mask runs,
including 10,920 truncated tapes. It used the payloads and
compatibility bits delivered by the table passes. Against the
earlier circuit it matched all 11,270 insertion and 27,271 join proposals, accepting
424 and 37 respectively. The tests cost 1,198,118,034 units
excluding inspection, loads and setup. The replay shares the earlier producer
and uses word cost formulas. Separately, 9,000 synthetic rows
included 37 with counter wraparound.

The [selector replay](urm-relay-audit.py) expanded 396,548 short
grouped transitions into 821,852 elementary actions with unchanged
work. The [joint storage replay](urm-span-audit.py) checked 315
programs, including 45 with no blocks. Across 945 blocks and 315
terminal pins it replayed 7,560 fields in 334,845 actions and 5,355
selections in 1,193,442 actions across 494,729 grouped steps.
Summing independent maxima with the incoming boundary gave at
most 6,971 cells in one block or terminal pin. Retaining these sums and the released files and
answer gave at most 42,573 cells per solve. These finite Python
checks share the earlier interpreters. They give no Lean build
evidence. See the [verification record](../../../VERIFY-197.md).

The [generated program](urm-emit-audit.py) matched the predicate
on all 69,905 quadruples of masks through width four and reused
4,096 pair results over 12,288 test calls. The [staging replay](urm-emit-stage-audit.py)
restored both payloads on 4,649 pairs. The [producer check](urm-emit-tree-audit.py)
matched all 215 pair calls on four joins with the two child tables.
The [reader replay](urm-needle-audit.py)
matched all six heads and the charge on 36,792 fields. The
[transfer replay](urm-fork-step-audit.py) covered 201,168 cases.
The [drain replay](urm-drain-step-audit.py) covered 11,907 short
comparisons and 29,791 cleanups. The [file check](urm-room-audit.py)
tested 396,548 selector transitions and checked 6,118 boundaries
across 62 named solves. It used grouped selections for the larger
runs. The [counting report](SIGNED-COUNTING.md) gives the details.

The [fork and split checks](urm-spindle-split-audit.py) covered
8,176 forks with stale cells and 64,897 score splits. The
[persistent file checks](urm-spindle-register-audit.py) compared
700 evaluations through the final write. The [controller
replay](urm-spindle-control-audit.py) compared 15,240 passes in
pairs on reused heads. On 26 named sessions it ran 30,404
selections in 92,266,812 transitions. The [decision replay](urm-decision-audit.py)
checked 13,454 paired passes on independent lengths and the
same 26 named sessions with stepped selections. The counters
totalled 589,314,516, 12,431,784 and 23,306 against
$p=1{,}494{,}251{,}170$. Adding the delivery charges gave
483,551,631,450 before the 140 outer transitions.
The [multiplier audit](urm-mill-audit.py) generated the command
table and checked 16,129 products at independent widths through
six against integers. Both cell outputs matched in 2,534 program
blocks and 6,056 named blocks. In the named sessions the
arithmetic cores cost 59,129,456, including 40,835,632 for
multiplication. This excludes the three counters above.
The [combined replay](urm-shuttle-audit.py) checked 23,064
paired words, 3,375 four-head scans and 3,232 filters against
integers. The 26 named sessions used 73,100 paired passes,
including both switches per block. The 62 solves and 40 filters
occurred in the expected order and cost 59,156,928 for arithmetic.
This brought delivery and the four charges to 483,610,788,378
before outer transitions and separate allowances.
The [verification record](../../../VERIFY-197.md) lists checks
and limits, including the shared arithmetic and references.

The [delivery check](urm-delivery-audit.py) covered 108 channels
on 18 named sessions. The [raw evaluator](urm-raw-audit.py)
checked 630 arbitrary programs and eight assembled solves.
The [physical selector](urm-spindle-pick-audit.py) passed
15,240 cases, including 5,080 multi-hit masks. The same
check repeated the program and named session tests with
physical passes in every lookup.
The [index check](urm-raw-index-audit.py) tested 15,240 batches
with stale free cells and 10,394 bank updates. It compared
40 probes and eleven index round trips with enumerated
families. For transfers above 96 bits these checks replayed
logical addresses without expanding the unary commands.
Lean remains **UNVERIFIED**. The [paper source](../../../preprints/general-urm-treewidth/paper.tex)
includes these results. Its PDF was rebuilt on 30 December.

The [controller replay](urm-ribbon-audit.py) checked 1,890
setups, 21,731 bank changes and every register in 1,050
arbitrary solves. On four assembled trees it tested three
rejections and 14 walks with seven index round trips.
All 4,750 full instruction boundaries met the storage bound.
The [verification record](../../../VERIFY-197.md) gives the
operation counts and shared routines.

The [frame replay](urm-frame-audit.py) generated 8,823,994
memory accesses in 90,402 calls on thirteen producer trees.
The [extent replay](urm-extent-audit.py) recovered 3,099
instructions across thirteen assembled programs and restored
all 2,535,957 program bits. In a separate check on four trees
the returned clocks drove 27,168 instruction steps in 68 walks.
These replays reuse the earlier producer and serial evaluator.

The [stack arithmetic replay](urm-serial-audit.py) compared 3,969
products and 21,824 cell pairs to integer calculations. It checked
525 arbitrary programs and eight assembled solves. The [index
replay](urm-serial-index-audit.py) compared 21,731 bank changes,
16,848 scalar probes and 2,400 arbitrary walks. The same four
trees gave 34 round trips against sorted optimum families.
These finite checks share the assembler and earlier cursors.
The [memory replay](urm-memory-audit.py) compared 88,095 supplied
traces with direct array accesses.

The [forward audit](urm-forward-audit.py) compared 37,477
sweeps, 38,864 offset sequences and 43,690 serial switches.
A separate metered pass checked 1,764 register writes and 588
answers against the list interpreter, sharing its arithmetic.
The [decision audit](urm-pulse-audit.py) checked 10,213 guard
cases and 7,980 walks with synthetic probes. On four routed
programs all 1,064 round trips matched the sorted families.
These tests do not establish Lean elaboration or kernel acceptance.

The [dispatch audit](urm-dispatch-audit.py) compared 10,578
frames with a buffered reader. On 13 trees the 83,216 tests,
44,006 sites and 455,358 port operations cost 749,012 in all.
The [counter replay](urm-counter-tape-audit.py) passed 47,050
cases and matched 56,034 additions during table reads, probes
and tag writes. The [width audit](urm-width-bank-audit.py)
checked 1,950 literals at 71 capacities and both suppliers on
952 bounded rows. The combined dispatch replay charged 90,402
initializations and 4,344,026 serial additions across the same
13 trees. All 2,535,957 program bits agreed. These Python tests
share the producer or table code and give no Lean verification.

The [projection](urm-projection-audit.py), [guard and score](urm-matching-audit.py)
and [rank](urm-reindex-audit.py) tests include tied values, repeated
pins, disabled positions and counter boundaries. The additional
join recount compared 2,450 codes on 338 synthetic child pairs.
Of 552 successes, 224 had negative sign and 256 lost multiple
values. In 110 cases the same key within a pair had both signs.
The two enumerators share the numbered scan. The [compression
audit](urm-compression-audit.py) compared the generated commands
with an independent adjacency map on 449 cases. All 1,283 removals
and 1,055 idle rounds agreed. It also checked scalar substitution
at every round and the final live forest by separate contraction.
The [gathering audit](urm-gather-audit.py)
compared the columns with sorted indexing on 1,146 cases, including
257 with parallel occurrences. Both tag sequences and gate
counts agreed when driven from the low length wires in all 1,146 cases.

The [code audit](urm-code-audit.py) checked 62 mask and width
combinations, nine final carries at maximum digits and 567
framing cases with 1,323 pass patterns and suffixes. All 21,294
bank round trips recovered the counter and suffix. Across
7,936 padded vectors, the wire test recovered all 315 fixed
points and rejected every vector outside the digit alphabet.
A further 638 vectors included 462 with nonzero padding.
All 66,641 child tests agreed with the integer reference.
The child reader preserved the suffix in 378 checks. The writer
and filter met their cost formulas for all 4,160 one-slot inputs
without occurrences, including malformed rank fields.
The audit compared 12,447 proposals with the Cartesian product
and the passing lists with gap insertion and two-chain merging.
It recovered all thirteen weak merges of two ordered
pairs below one shared label. In these 311 groups, 390,437 bank
bits brought the total to 671,649 bits each way. The raw tape
and stack together held at most 351 bits. In the [combined replay](urm-trial-audit.py)
on 13 trees, 461 of 38,541 proposals passed. The raw tape and stack used
964,659 and 10,453 bits respectively in each direction. The 570
child rows added 14,426 bits and the 38,896 counter phases added
1,352,374 bits each way for a subtotal of 2,341,912 reads and as
many writes. The bank held at most 36 bits. The raw tape held
at most 26 bits alone and 209 together with the stack.
The 355 sweeps required 117,149 control
observations per order.
The other 1,805 groups used none for these code loops.

The [table scan audit](urm-table-scan-audit.py) recovered 5,481
rows in 3,213 scans across all 63 suffixes through length five.
Cases include zero slots, empty tables, repeated rows and mixed
dimensions. All 1,008 tests of adjacent tables and the corresponding
nested scan charges passed. The 252 empty left tables triggered
no right scans. There were 441 scans of empty right tables.
The separate query loop restored the query for
all 16,129 ordered pairs of bit strings up to length six. The
71,508 paired positions took 143,016 reads, the same number of
writes and 262,911 end tests. The single-pass reader agreed with
the comparator on 76,218 framed probes, including 582 hits and
762 cases with zero fixed bits. It preserved both the older
scratch contents and the suffix. The 25,533 bounded cases used
5,285,730 width gates. Oversized cases used the general reader.
A second check ran all 2,061 bounded tag pairs for $0\le b\le8$,
with a suffix. All 117 cases with $v=3b$ attained the probe bound.
Only the nine with maximum key length attained the raw gate bound.
Across this grid the raw reader used 23,799,370 gates and 467,165
carry tests. The output loops preserved the suffix and fixed bits
using 42,894 tests and 1,264,720 gates for one generation per pair.
A further 1,022 cases varied the first count through 510 with two
suffixes at zero capacity using the general field width.
The raw reader also recovered all payloads and suffixes on 195
small frames. The fixed loop consumed 30,686 bits with 38,560
carry tests on 7,874 cases, including 4,817 truncated sources.
The audit checked exact charges
and suffix preservation in 23,058 insertions with 17,136 hits,
and 370 stack and table round trips. Their 1,656 collection keys
took 153,310 gates and 7,688 tests for tags. Reading the 908 stored rows
on those round trips used 1,487,040 gates and 43,956 carry tests.
All 3,213 suffix scans matched the predicted intermediate
reversal and restored the input, with 352,296 reads, 352,296
writes and 9,877,140 arithmetic gates. The 72,576 marker and
tag tests and 290,682 carries gave 363,258 decisions.

Each [combined replay](urm-trial-audit.py) produced 129 stored
tables with 1,983 new keys and 59 hits. The combined length at
2,171 boundaries per order fell on hits and never increased.
The space allowance also held after each bit of a probe. Writes exceeded
reads by 79,774 bits, exactly the total length of the tables.
The 2,042 queries contained 79,328 bits, including 77,662 in
new keys. Array order paired 3,627,963 bits and gap order
3,628,527. The two collection totals and the check eliminating
probed lengths agreed at every node.
The raw stacks used 81,499 bits each way. The 2,042 raw pops used
40,875 tag gates and 3,081,260 length gates. Their 75,647 carry
tests plus 7,894 marker and tag tests gave 83,541 decisions.
The 133 child scans,
including 21 right scans for the 21 left rows at joins, covered
2,164 rows. The two passes together took 170,732 reads, 170,732
writes and 175,060 decisions on 4,594 markers, 12,064 unary
bits and 158,402 carries. Their arithmetic used 85,000 tag gates
and 6,451,530 length gates. The [producer](urm-producer-audit.py)
checked the row identity, decision count and visit bound at all 129 subtrees.
Across the 13 trees, the 2,164 scanned rows plus 13 root rows
and 21 stored right rows equaled the 1,983 stored rows plus
215 join pairs. In 96 insertion groups array order differed from gap order.

The [row replay](urm-table-scan-audit.py) also fetched all 2,061
bounded dimension pairs without markers. The 507,998 bits cost
23,799,370 gates, 42,894 tag tests and 467,165 carry tests.
All suffixes survived. The [paired writer replay](urm-stream-audit.py) checked all 63
suffixes through length five on 64 patterns of group sizes.
The nested counter passed 11,592 further cases, restoring the
prefix and head and reaching at most 1,029 live cells. These
include a stress case with 1,024 empty lists and one list of
1,024 items. The return loop passed 13,608 checks of tree shape,
stack contents, step count and suffix, plus three 4,097-node
stress trees. The operand stack passed 64 three-block tests.
In each trial order the writers reproduced all 152,043 description
bits. Direct assembly from these bits agreed with the separate
parser and assembler on register events, clock and program. The
reader consumed 79,328 bits of unmarked rows. In all 13 trees per
order, its gate and carry totals matched the raw pops. The totals
below include this write and read, 18,735 framing tests, 75,647 carries,
8,670 header reads, writes and pop tests each, 258 return reads,
writes and tests each, the raw stack,
collection, child scans, code loops and output tags. The header
identity gave $2(129+2{,}042+2{,}164)=8{,}670$. Each order used
17,340 moves on the list tape and reached 211 live cells at most.
The return head moved 516 times and reached 24 cells.
For every tree the [peak calculation](urm-producer-audit.py) on
the separate parse agreed with the observed head displacement.
Adding those moves to the read and write columns gives 37,267,220
units of traffic in array order and 37,275,340 in gap order.
The separate waiting operand charge was 23,720 per order. Four
blocks holding 21 operands used 11,785 bits each way and 25 header
bits with six further operations each.
The raw, collection and linker writers each processed 2,042 rows
with 141,865 gates and 5,723 carry tests. All three together add
425,595 gates and 17,169 tests. Python
buffers recovered rows and trial outputs for the forward comparison
and may move suffix bytes internally. The figures count the modeled
bit operations.

| Order | Key comparisons | Probe width gates | Reads | Writes | Control tests |
|---|---:|---:|---:|---:|---:|
| Array | 81,978 | 160,079,575 | 18,584,795 | 18,664,569 | 17,201,087 |
| Gap | 81,990 | 160,139,055 | 18,588,855 | 18,668,629 | 17,206,085 |

Separately, the [stack replay](urm-spool-audit.py) matched every
raw pile and the entire description in each order. Both orders
used 1,069,780 reads, 1,303,322 writes, 2,373,102 moves and 541,467
tests, giving 5,287,671 operations. The allowance over 13 trees
was $40(152{,}043)+5(13)=6{,}081{,}785$. The replay also covered
4,032 nested groups and suffix combinations and 58,212 transfers
between two heads. It shares the trial and producer code with the
earlier audits. The table above excludes this separate charge.

The [operand tape replay](urm-operand-audit.py) passed 10,479
nested cases. In each order the four joins used 47,190 operations,
with 9,171 cells at the peak. The [local job replay](urm-job-audit.py)
passed 10,899 small cases. Across 129 nodes in each order it
matched all keys, instructions, operands, clocks and 2,535,957
program bits. Its two stacks reached 381,733 cells together.
Adding the writer, replacing the old operand price and including
12,606,929 operations for local jobs gives 72,410,097 operations
in array order and 72,423,215 in gap order before gates and
linker table access.

The [linker tape replay](urm-index-tape-audit.py) passed 2,793
small insertions and 2,800 root queries. In each order 2,042
insertions produced 59 competitions, and the 129 drains returned
1,983 rows. The node totals were 725,704,251 operations in array
order and 725,828,971 in gap order. All 13 root queries hit on
the first probe for a further 6,656 in either order. Before
attachment the sums are 798,121,004 and 798,258,842. The replay shares
the producer and register routines and compares each insertion
with a list scan.

The [attachment replay](urm-attach-audit.py) passed 3,175
synthetic cases including 590 partial scans. In each order it
matched all 2,042 delivered pairs against the list oracle and
checked the program and register trace. The four joins staged
21 right operands, used 21 left operands and matched 215 pairs.
Peak right storage was 9,170 bits. Adding 4,094,136 operations
gives 802,215,140 in array order and 802,352,978 in gap order
before gates.

The [two-pass replay](urm-fused-audit.py) agreed on both live
job stacks at every node in each order, including 669 empty
action groups and 59 repeated keys. The program still agreed
in all 2,535,957 bits. A port test passed 4,032 small cases.
Including 152,043 input advances and two units for each of 137,392 port
bits gives 802,641,967 and 802,779,805 before gates. The
[modular replay](urm-radix-audit.py) recomputed 2,134,929
coefficients. They all matched, including 29,702 negative
projections. The [signed report](SIGNED-COUNTING.md) details
the operations shared with the reference.

The [direct table replay](urm-handoff-audit.py) passed 1,600
nested cases and 11,200 root probes. On each traversal order
the reader popped 1,983 rows. The two traces still agreed on
the probes, register events and all 2,535,957 program bits.
The additional 3,180,569 units bring the totals before gates
to 805,822,536 and 805,960,374. This check uses parsed groups
and a job list to isolate transfers from the table.

Each run of 2,160 groups used 183,277,032 gates. Counting the
enables took 33,935, advancing the counter 10,368,854, admission
131,967,490 and trials 40,906,753. The trials included 11,989,791
compression gates. Adding the probe width gates, 3,122,135 gates
each for raw pops and description rows, 6,536,530 child scan gates
and the tag writer gates gives 356,563,002 outer
gates in array order and 356,622,482 in gap
order. The separate comparison meter recorded 7,337,904 and
7,339,044 gates respectively.
All 26 failed forest tests cleared nonempty retained masks.
The total includes work on 1,673 scans discarded by matching guards.
Of 2,042 raw rows, 520 differed from the Python reference.
Recounting ranks on live tokens alone explained 333,
stable score order alone explained 157 and applying both explained
30. All then matched with the same vertex names, orientations and
flags, before canonicalization. The ordered canonical rows,
decisions, signs, normalized scripts and 2,535,957 linked bits
agreed with the reference for each order. The checks share
canonicalization and register operations. The [verification record](../../../VERIFY-197.md)
distinguishes this replay from the pending Lean check.

[Numeric pin tests](urm-class-audit.py) reconstructed 60,640 chains
and compared 888,608 guards on matching restrictions. The [forest
audit](urm-forest-audit.py) compared the masks and loss flags with
component merging on 14,425 exhaustive and 120 wider cases. In the
producer it compared 1,140 reached scans with the cut test. All
ordered tables and 152,043 temporary description bits agreed across
13 trees. The Python producer shares compression and canonicalization
and skips some scans charged in the draft.

[urm-allocation-audit.py](urm-allocation-audit.py) matched the
reference on 166 runs over 2,188 nodes, with 60 allocations below
an occupied slot. It checked the exact gate charges and every
appended suffix. The [class audit](urm-class-audit.py) compared
122,385 guarded terms on labelled chains before summing.

[urm-class-audit.py](urm-class-audit.py) tested 277,317 first moves
with signed or zero output on 961 pairs of visibility masks.
[urm-producer-audit.py](urm-producer-audit.py) read 1,944 input bits
across 13 trees and generated 2,042 raw rows. Canonicalization changed
906. The ordered keys at all 129 nodes and all 2,535,957 program
bits matched the reference. These tests share Python transition
and forest routines and provide no Lean verification.

[urm-link-audit.py](urm-link-audit.py) checked 45,382 address
cases, 297 increments and 13 assembled programs. Reading 152,043
bits preserved each trailing suffix. All 1,983 rows and 2,535,957
program bits agreed with the integer writer. The Python payloads
are canonical key examples. The replay shares transition, selector
and gate routines and does not test generation of raw rows.

[urm-layout-audit.py](urm-layout-audit.py) compared bit operations
with direct sorting on 90 introduction lists and 22,282,497 input
assignments. On thirteen assembly fixtures it checked 1,052 layouts
and reproduced 2,535,957 program bits, including the final pins.
The writers share the schedule, literals and transition generator.

[urm-canonical-bits-audit.py](urm-canonical-bits-audit.py)
compared the circuit with direct orbit minimization on 27,386
rows. All 1,356 distinct representatives agreed. The gate count
matched in every nonempty layer. On 1,061 batches the stored
strings, references and competition operands agreed with a fold
on the direct representatives. This reuses the Python bit writer,
comparison and elementary gates. It gives no Lean build evidence.

[urm-sequential-audit.py](urm-sequential-audit.py) compared 450,582
registers and 1,052 answers against the routed evaluator. On fixtures
with at most two edges it ran 110 index round trips without caching.
It also checked 450 arbitrary tapes and 1,586 requirement prefixes.
[urm-key-bits-audit.py](urm-key-bits-audit.py) recovered 17,826 raw
rows and checked the comparison order at 129 nodes. These replays
share the Python assembler and slot model. They give no Lean evidence.

[urm-assembly-audit.py](urm-assembly-audit.py) writes the instructions
in right-fold order and tests two edge numberings. On thirteen trees
all 450,582 intermediate cells and 1,052 outputs agreed with the
forward Boolean compiler after renumbering. In sorted order all
1,052 outputs agreed with literal enumeration. The initial mask
test rejected 2,070 additional nonedge requirements. The compilers
share the Python slot transitions.

[urm-routing-audit.py](urm-routing-audit.py) compared 438,678
intermediate cells and 924 outputs with the original fixed circuits.
[urm-routing-index-audit.py](urm-routing-index-audit.py) checked
267,020 exclusion and mask probes against literal families and
6,532 rank/unrank round trips. The second test reuses cached binary
answers and charges each use. Both share the Python structural
compiler and elementary arithmetic circuits.

[urm-static-audit.py](urm-static-audit.py) reuses twelve fixed
circuits for 924 mask and weight queries. All 13,008 node tables
matched by live key. The stack interpreter agreed at every root.
The signed report details the gates, scans and conditioned indices.

[urm-lineage-audit.py](urm-lineage-audit.py) constructs assignments
for 43,673 guided histories, then restricts successful root orders
back to the pieces in 26,719 more readbacks. The named supports,
maps and rows agreed, including 506 changes of the full order within
a history. The 1,337 certificates covered all 1,205 root histories
on 165 inputs and the existence test matched literal uniqueness for
852 matchings. It shares the Python branch lists, numeric replay and
named path routine. The [signed report](SIGNED-COUNTING.md) gives
the bounded wire checks.

[urm-incidence-audit.py](urm-incidence-audit.py) replays 158,597
local matching and rank assignments on 163 inputs. It walks paths
of the full named forest after pruning leaves, uses an original
minimum on each path, finds both maps and reuses them at the next
scan. It compared all 155,416 accepted readbacks, including 1,518
at joins, 29 opened segments and 67 changes of surviving occurrence
names. It shares the numbered Python transitions and the safety
test. [urm-radix-audit.py](urm-radix-audit.py) compares residues
against signed arithmetic and checks index queries. The
[verification record](../../../VERIFY-197.md) lists the exact scope.
Neither check establishes elaboration or kernel acceptance.

Run `python3 -B urm-slot-audit.py` to compare the fixed-slot Python model
with histories, numeric cells and literal roots. The 5,254 table and
394 root checks passed. No Lean or PDF build ran on xanthe. The TeX
source is newer than the PDF.

Run `python3 -B urm-fiber-audit.py` to compare the complete history
of choices with its numeric cells before combining identical outputs.
It also checks the projected weak merges of [URMFiber](URMFiber.lean)
and [URMVisibleMerge](URMVisibleMerge.lean) for all visibility masks
on two chains of up to four classes each. The [verification record](../../../VERIFY-197.md)
lists the results, shared Python routines and pending Lean checks.

Run `python3 -B urm-class-audit.py` to fix the actual numeric child
cells before testing each accepted branch. It reconstructs all parent
orders from labelled classes, compares each against direct enumeration
and restriction, then compares the signed sums. All 82,018 accepted
cells and 81,706 local sums agreed. These finite Python tests leave the
Lean drafts **UNVERIFIED**.

Run `python3 -B urm-profile-audit.py` to compare the profile list
of each history with direct enumeration, retaining repeated masks.
The root check separately counts ordered bridge batches without
signs. All 84,549 profile positions and 356 grouped root comparisons
agreed. The [verification record](../../../VERIFY-197.md) includes the
reported bakkie failure in `URMRescale` and the pending source repair.
The successor Lean is **UNVERIFIED** and the PDF awaits rendering.

Run `python3 -B urm-original-audit.py` for the two new comparisons.
The first checks restored forests on original edge names. Of 46,032
successful recompressions, 130 changed surviving names while preserving
endpoints and scores as a multiset. The second uses the numbered Python
model to compare forced histories with prescribed activity and direct
order counts for 841 matchings on 165 inputs. These checks do not
establish the inductive correspondence in Lean.

Run `python3 -B urm-cut-audit.py` for a finite check of substitution.
It enumerates all vertex colorings and separately tests deletion of
each selected occurrence. All 57,264 gluings of safe inputs agreed
on the verdict before and after compression, with 34,389 rejections.
The 23,591 successful readbacks include individual inputs and unions.
The check uses the slot audit's Python scan and canonicalization.
A separate pass over 67,004 assignments compares deletion on the
original active graph with numeric replay. All 64,169 successes
agreed on terminal bottlenecks and the origin of live values.
See the [verification record](../../../VERIFY-197.md) for scope and
the pending coordinator checks.

Run `python3 -B urm-level-audit.py` for the labelled replay.
It recovers each full merge and both restricted orders before
comparing all 33,174 positions against direct enumeration. All
660 masked histogram comparisons and both sets of 1,433 index
round trips passed. The [signed report](SIGNED-COUNTING.md)
details the shared routines and scope. Lean remains **UNVERIFIED**.
The updated TeX awaits the coordinator's PDF build.

We make no priority assertion. Indexed searches were repeated, but live
Google results were not inspectable in the research environment.

## 7. Signed optimization via a canonical table

The repository also contains a different implementation in Lean. Its canonical
states use threshold connectivity tables for the inside and outside of the
bag. Its proof includes Kotzig's theorem, the rank certificate, and exact
natural-weight optimization on valid nice decompositions. We use that
optimizer as a value oracle. This section does not identify its states with
the compressed forests in Section 3.

Let $A$ be any set of selectable edges, and let the objective $w$ take
integer values. Run the natural-weight optimizer on the original graph with
weight $\max(w(e),0)$ on $A$ and zero elsewhere. Write $v(A)$ for the result.
Every uniquely restricted matching contained in $A$ has signed weight at
most $v(A)$. For the reverse inequality take an optimizer for the modified
weights and keep just its positive edges in $A$. The remaining matching is
uniquely restricted, since any alternative on its endpoints could be
extended by all the removed pairs. Its signed weight is exactly $v(A)$.
The mask only changes the objective. Removing an unselectable edge from
the graph itself could destroy an alternating cycle and invalidate the test.

To recover a witness, start with the set of entries of an edge list and fix
$k=v(A)$. For each entry $e$, discard it from the current set $R$ if
$v(R\setminus\{e\})=k$. At every step $v(R)=k$. After a failed deletion,
every weight-$k$ solution in the remaining set contains $e$, since otherwise
it was already a solution when deletion was tested. This persists under
further restrictions. At termination an optimum in $R$ exists and contains
every surviving edge, so $R$ itself is an optimum. Repetitions are harmless.

With all introduced edges listed this returns a signed optimum for the
graph. The reduction uses one initial call and one call per list entry.
Each call has the same transition count bound as the natural optimizer.
This gives polynomial overhead and does not establish the linear dependence
discussed for backtracking in Section 3. Erasing zero-weight choices can
change multiplicities, so this argument does not justify counting optima.

The Lean files `SignedOptimizer.lean` and `Recover.lean` prove this reduction
for finite linearly ordered vertex types. The theorem `recoverSigned_spec`
covers arbitrary lists of selectable edges. The theorem
`recoverSigned_optimal` specializes to a list containing exactly the
introduced edges of a valid width-$t$ nice decomposition. For a list of
length $q$ and a decomposition of $L$ nodes, it proves optimality of the
returned matching and bounds the aggregate table transition count by
$$
(q+1)L\,2^{(t+2)(18\lfloor\log_2(t+2)\rfloor+72)}.
$$
This count assumes tabulation and excludes bit costs, list processing,
and decomposition construction.

For a required set $R$ and selectable set $A$, add
$1+2\sum_{e\in A}|w(e)|$ to the weight of each required edge.
Any feasible solution containing $R$ beats every solution missing a
required edge, since the bonus exceeds the entire objective range.
Among solutions containing $R$ it is a constant shift.
In `Mandatory.lean`, `recoverRequired` returns an optimum
or reports infeasibility if the recovered matching misses a requirement.
