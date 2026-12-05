# A recognizable nonaffine radial class with deterministic n^{O(k)}

Let D_i be the actual terminal-shortest directed support of each
nontrivial commodity after dropping other terminals (safe once the
original distances have been computed). Let π_h be the original
forward distance capped at the original terminal distance, as in
[Cao–Qi–Wang §2](https://arxiv.org/html/2611.34013v1#S2).
An **extremal center** is p∈R^k such that, for every active (i,v)
with v in D_i, d_i(v)=π_i(v)−p_i is either a minimum or a maximum
of d(v)=(π_h(v)−p_h)_h. Multiple extrema are allowed. On this
recognizable class, directed k-DSP can be decided and its witnessing
paths found deterministically in n^{O(k)} real addition/comparison
operations, whether or not the union of D_i is acyclic. No general
existence of p is asserted.

## One split, and monotone radial pieces

On an i-edge, every d_i−d_h is nondecreasing: π_i increases
exactly by the positive arc weight and each other capped π_h
increases by at most that weight. This remains true at capping
edges and for unreachable foreign sources. Declare a vertex of
D_i outward if d_i=max d, and otherwise inward; the latter is
necessarily a minimum. All-equal vertices are outward. An i-path
can switch inward→outward at most once and cannot switch back.

The nonaffine radial scalar R(v)=max d(v)−min d(v) is
nonincreasing on an inward path and nondecreasing on an outward
path: in the first case R=max_h(d_h−d_i), in the second case
R=max_h(d_i−d_h). For a label whose two terminals have opposite
required signs, guess the *actual* cross-sign original support arc
(u,v) to bridge its pieces. An entire same-sign label needs no
bridge, and an inconsistent sign order cannot have a path. The
fragment terminal pairs are s_i→u and v→t_i for a bridge, or
s_i→t_i otherwise. Singleton fragments are allowed. This guesses
at most one arc per original label, with n^{O(k)} possibilities
after parallel arcs are safely coalesced by minimum weight.

## The same-radius tie invariant

Define S(v)=Σ_h(max d(v)−d_h(v)). On an outward arc, S is the sum
of the nondecreasing gaps d_i−d_h. On an inward arc in a common
radius band, S=kR−Σ_h(d_h−d_i), so it is again nondecreasing.
If S ties on such an arc, every summand is individually unchanged:
otherwise their total would change by its monotonicity. The two
vertices therefore have the same projective position, so the increment
of π_1 is the arc's strictly positive increment of π_i. Consequently
the original-oriented union of all allowed same-phase arcs within any
one exact R band is a DAG, topologically ordered by (S,π_1).
This remains valid even if a vertex is inward for one label
and outward for another. Cross-sign bridging edges are external
to this local DAG and are already guessed.

## Global and band DPs

Process the distinct R values in increasing order. Each one of the
at most 2k fragments contributes at most one vertex interval to
each band by monotonicity; this includes the inward paths, which
are swept backward only in the **ordering of bands**. Maintain a
next-vertex token (or done) for each fragment. Initially the token
is its low-radius terminal, i.e. its original start for outward
and original end for inward. When a band is processed, a token
that skips this band remains unchanged. For each fragment whose
token is in the band, guess its other in-band endpoint plus actual
cross-band original support arc to its next band, or its prescribed
other fragment terminal and no outgoing token. If the sweep direction
is backwards, a cross-band original arc goes from next (higher-R)
head toward the current in-band endpoint. Orient each local pair
in the **original** direction, regardless of the sweep direction.

Find pairwise vertex-disjoint connecting subpaths for these local
pairs in the band DAG, restricting each fragment to its own D_i
and phase. The ordinary earliest-token DAG method suffices: advance
the earliest unfinished vertex in the common topological order
along any allowed outgoing edge, never using another token vertex;
retire a target only when it is earliest. All abandoned vertices
are then earlier than any unfinished token, so no forgotten vertex
can be reused. The local test includes different fragments of the
same label as distinct mutually disjoint colors and handles legally
coincident own endpoints as singleton paths. It rejects sharing any
endpoint between two distinct fragments.

If two future tokens agree, either reject now or when that future
band is processed. Since all original vertices lie in exactly one
band, disjointness of all in-band decisions implies global
disjointness of the glued fragments. Correctness of the already
guessed bridges follows by matching their endpoint vertices. For any
original solution, its phase-split arcs and every band subpath give
one of these branches. Conversely the assembled original routes
stay in their original D_i, so telescoping shows shortest length.
Bridge endpoints are mandatory fragment endpoints, including if the
bridge is within one band; they are checked for sharing just like
every other vertex. No label is considered disjoint from itself by
default. At most n^{2k+O(1)} token vectors per band, n^{O(k)} endpoint
guesses and n^{O(k)} local DAG work suffice. Enumerating O(n) bands and
the bridge/candidate-center choices preserves n^{O(k)} overall.
Concrete paths follow via predecessor records in both DPs.

## Finding a center in the original arithmetic model

A center need not be provided. Fix one hypothetically feasible p and,
for each (i,v), one witnessed max/min choice. Each choice is a system
of difference constraints on p, one per other label. A maximum means
p_i−p_h≤π_i(v)−π_h(v); a minimum is the reversed inequality.
Turn each inequality p_i−p_h≤c into an arc h→i of length c.
Feasibility excludes negative cycles. Add a virtual source with
zero arcs to every label. Its finite shortest distances form a
feasible vector; choose a minimum-hop shortest path for each label.
One predecessor edge per label can be chosen to decrease its
minimum-hop distance, so these predecessors form a rooted forest.
Each predecessor edge is virtual or prescribed by another label
and an original vertex, with an observed π difference as weight.
Enumerate every possible such forest, calculate its values by
addition along its edges, and test the entire actual support condition
directly. At most (1+(k−1)n)^k guesses suffice. No LP, determinants,
multiplication of input reals, or enumeration of 2^(kn) sign choices
is used. If no vector passes, report outside this tractable class,
not NO for the underlying disjoint paths problem.

## Optional O(k) defects

The same algorithm allows a center with q bad vertices globally,
where any bad active pair at a vertex puts that vertex in the bad set.
For a witness p, repeat the difference-constraint proof on good
vertices only. The same forest enumeration finds a center with at
most q bad vertices by direct recount. Guess the ownership and
order of visited bad vertices, plus the original support arcs
entering and leaving them; no bad vertex can be used twice. Remove
the entire bad set from local routing, reserve its chosen usage, and
build the ≤k+q remaining pieces between the guessed incidences.
Consecutive bad vertices and bad terminals use the guessed actual
edges directly, including empty pieces. Split each remaining piece
once by phase as above. This costs n^{O(k+q)} including at most
(k+1)^q q! ownership/order patterns and n^{O(q)} incidence guesses.
It is n^{O(k)} for q=O(k). This is an extension of the paper proof;
the exact controls below test the zero-defect class.

## Limits and controls

A vertex on all k terminal-shortest supports can have at most two
distinct adjusted potentials at an extremal center, since every
coordinate must be minimum or maximum. The all-three-support affine
counterexample (sibling ALL-THREE-SUPPORT.md) violates this class
for every center. For each fixed coordinate pair its 3N differences
are all distinct: at one stage the two owning labels have opposite
signs and magnitudes s or s/8, while the third curve has magnitude
7s/8; different stages have disjoint magnitudes by ratio 64. Thus
at most one old point per coordinate pair can gain an equality
under a fixed shift. At most three of all 3N old points can be
aligned, so every p has at least 3N−3 bad old vertices.
Nevertheless the next section identifies this same example as
radially tractable using its actual shortest supports.

`python radial_check.py` exhaustively compares the radial-gluing
implementation against original three-shortest-path tuple search.
It checks 439 generated reachable instances (44 YES, 395 NO),
167 with a nonzero discovered forest center. It also checks a
constructed YES and a constructed NO with genuinely cyclic shortest
support unions, and rejects the earlier all-three family as outside
the promise. The small in-band checker enumerates paths instead of
using the polynomial-exponent DAG-token implementation of the proof.
No unrestricted exponent claim and no full Lean formalization.


## A separate canonical directed-support valley test

A supplied scalar score R need not come from an extremal center.
For each label, use its actual directed support paths as a
certificate of phases. Require that no strictly increasing-R edge
can precede a strictly decreasing-R edge on any directed path of
D_i. Mark inward precisely the vertices that can reach the tail
of some strictly decreasing edge (zero-length reach is allowed).
This set is predecessor-closed. An inward-to-inward arc cannot
strictly increase, as from its head one can continue to a decrease.
An outward-to-outward arc cannot strictly decrease, as its tail
would then be inward. These are exactly the sign and monotonicity
properties used by the band sweep. Also require the original-
oriented union of within-band, within-phase arcs to be acyclic.
This last check is explicit here, not inferred without an
extremal center. The pair of conditions is polynomial-time
testable for supplied R by backward reachability and topological
sort in the relevant labelled graphs. The same n^{O(k)} routing
then applies. This is a promise on all allowable support arcs,
not on one given witness.

One may enumerate q exceptions Z, delete them for the recognition
test, and use the same globally guessed exception incidences as
above when routing. This gives n^{O(k+q)} time, for a supplied R
and bounded q, with no center-finding hypothesis. One useful
choice is the projective diameter about the origin. It recognizes
the prior all-three affine obstruction after taking just its
15 non-old vertices (anchors, gates, and private terminals) as
exceptions: only the old baseline chain edges remain in each
D_i, all strictly descending in R=s_r, with no equal-band edges.
The unique disjoint tuple need not be known to pass this test.
One can also include any geometrically chosen fixed list of n^{O(k)}
candidate scores, without changing the exponent on the promise
that one score passes. There is no guarantee for unrestricted
inputs that any such score works.

`RadialCore.lean` kernel-checks the ordered finite-sum tie lemma
for integer progress lists (standard axioms, no native evaluation).
`python valley_check.py` checks directed-phase recognition after
the fifteen-vertex deletion on all seven all-three graph sizes.
The separate WINNER-CUT.md supplies the max-plus separator barrier.
