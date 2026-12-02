# Prescribed edges at four-edge cuts with coincident terminals

Let a simple quartic graph be the edge-disjoint union of a red and a blue
Hamilton cycle. For any **nontrivial** four-edge cut (both shores have
at least two vertices), a set of at most three red edges containing a
cut edge belongs to a second Hamilton cycle. No assumption of distinct
terminal vertices is needed. In particular, the marked red edges need
not be disjoint. This extends [the distinct-terminal cut result](../sheehan-marked-four-cut/CUT-MARK-PARITY.md).

Both displayed cycles cross the cut twice. Each restricts to a spanning
path on each shore; its own ports are therefore at distinct vertices.
The two paths are edge-disjoint. In a simple graph a shore satisfying
this with at least two vertices has at least four. Endpoints of different
colors can be the same vertex. Label cut incidences 0,1 for red and
2,3 for blue, consistently from one shore to the other. Let q0 denote
01|23 and q1,q2 the two mixed matchings.

On a shore a spanning two-cover is a vertex-disjoint pair of paths
covering the shore, with the four named port incidences as their ends.
One path can have no edges, if its two terminal incidences are at the
same vertex. The two covers glue across all four cut edges to a single
Hamilton cycle exactly when their matchings differ. In the finite
connectivity check a zero-edge path still joins the two named cut
incidences; a degree-two vertex is not visited twice.

## Loopless closures and parity

If either shore has no internal mark, close its red ports and its blue
ports separately using q0. The two added edges are labeled, and each
is loopless even when they touch or are parallel. [Thomason's Theorem
2.1](https://www.dpmms.cam.ac.uk/~agt2/HC.pdf) applies to the quartic
multigraph. Its decomposition parity implies there is a different
decomposition separating the two added edges, giving a new local
red-port path. Splice it into the original red cycle.

In the remaining case there is one cut mark and one internal mark m
on each shore. It suffices to consider shores whose red-port path
through m is unique. For a shore write T(q) for the number of marked
spanning two-covers of pairing q with Hamilton complement in the
remaining shore edges. Applying same-cycle decomposition parity to
the red closure in q0 and m gives

    1 + T(q1) + T(q2) = 0 mod 2.

The 1 is the unique reference red-port path, when the closures are in
different cycles. When both closures lie on the marked cycle, cutting
them off produces a cover of pairing unequal to q0. If those edges
share an endpoint, that endpoint becomes the zero-edge path. Conversely
gluing any such cover with its closures makes a spanning cycle; the
Hamilton complement is exactly the other cycle of the decomposition.

If the two shores have marked covers of unequal pairing, glue them
across all four cut edges. Otherwise they have the same sole possible
marked pairing a, one of q1,q2. Let b be the other mixed pairing. A
coincident pair of used port incidences must be matched to one another
in any cover, since the cover cannot visit their vertex twice. The
three perfect matchings of four incidences match each incidence to
three different partners. Consequently b joins no coincident pair on
either shore, and the completion using b is loopless. This is why the
proof does not need Thomason's theorem for loops.

In each completion by b, apply same-cycle parity to m and the added
edge incident to the label of the cut mark. The number of contributions
that use both added edges on the marked cycle is exactly T(a), which
is odd. Thus an odd number uses just the selected added edge on the
marked cycle. Removing it yields a spanning marked path on each shore
with the same pair of cut labels, one prescribed red and one blue.
They glue to the required second cycle.

## All three internal marks when one shore shares both terminals

Suppose on one shore the red and blue endpoint *sets* are identical. Then
up to three red marks are preserved even when none crosses the cut.
An unmarked shore has a red reroute as above, so suppose the mark split
is one and two. If the shared-endpoint shore has one mark, the first
parity identity rules out a unique marked red-port path: any two-cover
would have to consist of two zero-edge paths, which cannot cover the
shore of at least four vertices. If instead the shared-endpoint shore
has two marks, its original red path is also a path between its blue
ports. The other shore has one mark. Either it has a second marked
red-port path (which finishes), or a marked blue-port path by the
one-mark parity argument below. Glue the latter through the two blue
cut edges to the unchanged red path through the two marks.
Consequently in this cut type no condition on where the marks fall is
needed.

## Sliding the cut and common intervals

A shared red/blue port vertex has exactly two cut edges and two internal
edges. Moving it to the other shore swaps these pairs and leaves a
four-edge cut. The shrinking shore originally has at least five
vertices: a shore on four would have both three-edge paths fill K4,
so no vertex could have two internal edges. Thus the moved cut remains
nontrivial. If an internal red mark meets the shared port vertex, it
crosses the moved cut. The theorem now applies even if all three
marks were originally internal. The same argument can be repeated
along any sequence of such cut slides that reaches a mark.

For a partition into common red and blue intervals, the earlier
[common-block proof](../sheehan-marked-four-cut/COMMON-BLOCKS.md)
extends to coincident endpoints. If all marks are internal and their
number is at most the number of nonsingleton blocks, an unmarked
nonsingleton block can be rerouted by q0. Otherwise each nonsingleton
block has one mark. Append a local vertex joined to its four named ports,
using distinct edges even at repeated endpoints. This is still a
loopless quartic multigraph. The parity argument with its two red
incident edges gives a marked blue-port path whenever the marked
red-port path is unique. Assemble the blue paths across the blue
interblock edges; singleton blocks simply use their two blue edges.
At least two blocks are required so these interblock edges distinguish
the result from red. The result for a crossing mark instead uses the
cut of any block whose two shores are nontrivial and whose boundary
contains a mark.

[CoincidentPorts.lean](CoincidentPorts.lean) verifies the finite
matching identification and looplessness implication, plus cut-size
arithmetic. The graph argument is written, not fully formalized.
Run `python3 replay-coincident.py` for independent exact Hamilton-cycle
witness replays, including repeated ports on both shores and common
partitions with singleton blocks. This does not settle arbitrary
internal marks, cuts with a singleton shore, or Sheehan's conjecture.
No priority claim is made.
