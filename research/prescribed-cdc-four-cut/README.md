# A four-edge-cut reduction for prescribed circuit double covers

Given a bridgeless loopless cubic graph G and vertex-disjoint prescribed
circuits S, write H = G − E(S). The question is whether there is a multiset
of simple circuits containing each prescribed circuit and using each edge
twice. Assume that H is connected. The result below reduces instances,
not the entire conjecture.

## Reduction

Let δ(A) be a cut of size four, exactly two of whose edges are in S,
with both shores larger than two vertices. Suppose **both** H[A] and
H[V−A] are connected. Then either G has the desired cover or a strictly
smaller promised instance obtained by capping one shore does not.

The word “cut” refers to the four physical edge occurrences, which are
labelled consistently on both shores. In a simple-graph-only category
require the endpoints of the cut on each shore to be distinct, or use
the loopless multigraph formulation. Capped shores are bridgeless:
their induced shore is connected, every newly attached edge and the
central cap edge lie on a circuit, and for any original internal edge
its two ends have an alternate connection after removal. Indeed any
excursion into the discarded shore in an alternate walk in G can be
replaced by a walk through the connected cap. A circuit may have two
edges if those are distinct parallel edges.

**Proof.** Name the ports s1,s2,h1,h2, the s-ports being the two
prescribed cut edges. The same prescribed circuit uses both s-ports
since each circuit meets a cut evenly. Its restriction to each shore
is one path; replace the other shore by a cap consisting of two new
adjacent vertices. Assign two ports to each cap vertex. The capped
prescription closes the original prescribed path via the cap: through
one vertex if s1,s2 are grouped, through both if separated. All other
prescribed circuits in the shore are retained. The capped complement
is connected for every pairing used below: the original H in the shore
is connected, and either the central cap edge connects both new
vertices and both h-ports join it to H, or the central edge is prescribed
but each new vertex attaches via one h-port.

In any circuit double cover of a cubic graph, each unordered pair of
incident edges at a vertex is used as a turn exactly once. For the
three pair counts x,y,z this follows from x+y=x+z=y+z=2. Removing the
cap from its cover leaves internal circuits and four interior path
occurrences: two at each port. A path may have length zero when two
ports have the same old endpoint. Every path is simple. The question
is how their endpoints are paired, **not** which turns were used
inside the cap.

* **Grouped cap:** put s1,s2 together and h1,h2 together. Reserve the
  prescribed s1–s2 path and also the h1–h2 path. The latter is
  forced: its cap circuit uses the turn between the h-ports, so it
  cannot use the central edge without revisiting the h-cap vertex, and
  it cannot use the within-s turn, which already occurs on the
  prescribed circuit. The two circuits using the central cap edge
  each pair an s-port with an h-port, and visit both cap vertices only
  once. The two residual interior paths therefore give one of the
  two mixed perfect matchings of the four ports.
* **Mixed cap:** put one s-port and one h-port at each cap vertex.
  The prescribed circuit uses the central edge and supplies the
  reserved s1–s2 path. The other circuit using the central edge
  supplies the reserved h1–h2 path by the unique-turn property.
  The two remaining paths correspond to the within-vertex turns.
  If those turns belong to different circuits, the residual matching
  is exactly the one defining the two cap groups. If they belong to
  one circuit, removing the two cap vertices yields two
  **vertex-disjoint** paths, with potentially different pairing.
  In particular a miss from the intended matching certifies
  disjointness. This distinction is essential.

Use grouped caps initially on both shores. If their residual matchings
agree, glue the paths in matching pairs. If the grouped outcomes
differ, retry each shore with the mixed cap defined by the *other*
shore's grouped matching. A hit glues to that grouped cover. If both
retries miss, their residual paths are vertex-disjoint on each side.
Equal matchings then again glue in pairs; different matchings
alternate to one circuit that crosses the cut four times, visiting
all four ports. It is simple because the residual paths on each
shore are vertex-disjoint.

Independently glue the two reserved s-paths via s1,s2, recovering the
exact prescribed circuit, and similarly glue the two reserved h-paths.
Keep all internal circuits as well. All internal edges retain their
prior cover multiplicities. Each port occurs in exactly one reserved
path and one residual path, so each cut edge is used twice. Matched
paths make simple circuits because their two shores are disjoint;
this holds even if two ports coincide at an endpoint on one shore.
The two double-miss paths in a shore cannot share an endpoint:
disjointness includes endpoints. The total number of smaller capped
instances tried is at most four. QED.

In particular a minimal counterexample in the loopless multigraph
category has no such 4-cut. This does not say the shortest cycle of a
counterexample has length five or more and does not exclude cuts
disjoint from S. If one H-shore is disconnected, the mixed retry on
that side is not justified; no claim is made in that case. For a
relative small-cut baseline: a 2-cut has no S edge since H is
connected, and capping with an edge and pairing both path occurrences
works. A 3-cut has zero or two S edges; cap it with one cubic vertex.
Every distinct pair of ports is then exactly one interior path.
If S crosses the cut, H has only one crossing edge, making both
H-shores connected and the capped prescription valid; if S does not
cross, the cap itself connects every H component to every other
because H was connected globally. These smaller-cut observations are
standard-type reductions.

## Checks and neighboring literature

`fourcut.py` exhausts the capped prescribed cover choices needed for
two eight-vertex positive fixtures. It independently checks that all
glued edge sets are actual simple circuits and that the multiplicity
of every graph edge is two. The second fixture triggers the important
double-miss branch with a genuinely different residual matching.
`FourPort.lean` checks in ordinary Lean the complete finite matching
algebra and the logical retry certificate; the graph proof above is
not fully formalized.

The prescribed conjecture is [the Open Problem Garden question](https://openproblemgarden.org/op/cycle_double_covers_containing_predefined_2_regular_subgraphs).
[Recent work on ordinary-CDC 4-pole behavior](https://doi.org/10.26493/1855-3974.3409.c13)
studies cycle-separating 4-cuts in minimal ordinary CDC counterexamples.
This proof uses the added prescribed crossing circuit and the connected
complements of its two traces; it is not a claim that ordinary 4-cuts
are always reducible. This written proof and computational control are
independently derived here; no absolute priority claim is made.

### Separate rank-three route, not part of the reduction

[Hušek and Šámal, Theorems 3.16 and 3.18](https://arxiv.org/html/2607.24724v1#S3.SS4)
give a direct comparator. If G has a two-coordinate binary flow with
sole zero edge e=uv and H has three edge-disjoint u–v paths counting e
itself, then G has a prescribed 5-cycle double cover. Indeed by
subcubic degree the other two paths are internally vertex-disjoint.
Take F to be S together with e plus the first path. The second even
subgraph consists of e plus the second path; its intersection with F
is exactly the matching {e}. The binary flow restricts to a
nowhere-zero 4-flow on G−e, so Theorem 3.18 applies directly. A flow
defined only on the contraction G/S does not on its own imply this
corollary: lifting it to G may introduce additional zero edges on S.
This is a published-theorem corollary, not a new characterization.
