# Exact one-facet Q8 search with connector reoptimization

## Result and scope

The 50 starting labeled 682-edge graphs are in SOURCE-50.json (frozen
connector-walk input). Exact one-facet search finds two new *labeled*
682-edge graphs, in NEW-682.json. Each differs from zero-based source
20 by adding edge (145,147) and deleting respectively (19,147) or
(17,145). Both have degree histogram {4:1,5:170,6:85} and square histogram
{1:295,2:12,3:1485}; their 12 squares with two chosen edges show they
are nonodd. The earlier saved nonodd 682 witness has minimum degree
five, so the new graphs are not isomorphic to it. The two new
graphs are also not isomorphic to each other: the multiplicities of
(degree, sorted neighbor degrees) differ (signature.py). No absolute
priority claim is made. The expanded 52-state
catalogue is closed under connector-only moves and under all one-facet
moves with at most two actual deletions that preserve 682 edges, even
with arbitrary many additions and any optimum connectors. For at most
three actual deletions there was no improvement to 683 or higher from
any of the expanded states. Three-deletion ties were not enumerated.
No global Q8 upper bound, arbitrary-facet neighborhood, or Lean
formalization is claimed here.

## Exact model and reduction

For each state choose any of eight coordinates and either side as
the edited Q7 facet A; the other facet B is fixed. Duplicate ordered
(A,B) pairs can be collapsed: compress the removed coordinate,
do the same optimization on the same two edge sets, then restore
that coordinate. For global **objective** this is exact for any
duplicate labels. For labeled tie closure, the complete replay
also handles the original axis/side embeddings for duplicates
(see the note below).

Given any internally square-free A', a square crossing the chosen
axis appears precisely when its two projected internal edges are
both present in A' and B and both connector endpoints are selected.
Thus legal connector choices are independent sets in A' intersection B,
a bipartite graph. By König's theorem the optimum objective is

    |A'| + |B| + 128 − maximum_matching_size(A' intersection B).

The solver computes a maximum matching via successive augmenting
paths. Each accepted graph is reconstructed from a maximum independent
set via the standard alternating-reachability construction and checked
against all 1,792 literal squares. The independent Python replay
Every simple 4-cycle of a hypercube is such a square: its four flips use exactly two axes, each twice, and they must alternate.
enumerates *all* optimum connector sets for each resulting tie model:
each must contain all unmatched vertices and choose exactly one
endpoint from each matched edge. An unmatched endpoint forces its
neighbor out; any edge from matched left pair i to matched right
pair j gives the Boolean implication "choose left i ⇒ choose left j".
Propagation and two-way branching exhaust those assignments.

## Completeness of the addition/deletion search

For each set R of r old facet edges removed (not re-added), every
candidate addition was absent from A to begin with. For a missing
edge e, inspect the six internal squares containing e. If the other
three edges of one square were all originally in A, that triple is
a *blocker*: some member must be in R. The list of initially addable
edges is exactly those for which R hits every blocker. This condition
is necessary for any final solution, and sufficient for individual
addability into A−R. Combinations are enumerated by binary subset
search, testing the actual internal squares on each insertion. This
checks higher-order conflicts too. The number of additions is not
capped: in this model one addition can cost one optimal connector.

In search-two.cpp every old deletion set of size zero, one or two
is scanned. An e with no original blocker is available universally.
Otherwise one deletion must be in every blocker. For an unordered
deletion pair, either one deletion already hits all blockers, or one
member lies in the first blocker and the other lies in every blocker
missed by the first member. Candidate duplicates are removed.

In search-three.cpp the threshold is strictly >=683. There are at
most one baseline addable edge per model, and the objective using
that edge alone without deletion is checked to be <=682. If a triple
unlocks no further edge, it cannot improve: deleting old edges changes
the maximum matching by at most one per edge, so never raises the
total objective. To enumerate every other triple, for each originally
blocked e branch on the three edges of the first unmet blocker,
stopping at a hit set or depth three, then extend all such hit sets
to triples. Any unlocking triple contains a hit set from that DFS.
Grouping by triple gives the same exact addition list as a full scan.

The original optimum is 682. Removing r facet edges can invalidate
only the original matched edges among them. With s such invalid
matching edges, and m currently added plus u still available, the
upper bound is 682−r+s+m+u. This justifies the cheap prune. Once the
matching is recomputed at a node, every future addition increases
the objective by at most one, giving the tighter DFS bound. Neither
bound assumes the optimum connector set remains fixed.

## Counts

For the original 798 unique ordered models, zero / one / two-deletion
case counts are 798 / 238103 / 35403623, with matching DFS node counts
800 / 35517 / 760298. There are 46 nontrivial edited-facet tie hits,
which after all optimal connector choices give four labeled
graphs (two already present). For exactly three deletions,
23,019,121 unlocking triples are scanned and 67,995 matching DFS
nodes are visited with no 683.

The two new seeds add 30 ordered models. Their zero / one / two
counts are 30 / 8950 / 1330606, with DFS node counts 32 / 2452 /
51711. Their 46 nontrivial hits give six labeled graphs, all already
present among the 52. Their r=3 search scans 2,129,454 unlocking
triples and 10,693 DFS nodes, with no 683. Connector-only enumeration
has 420 optimum choices over 52 × 8 axes and creates no new graph.

## Reproduce

Run ./replay.sh (Python 3.10+ and a C++17 compiler, no network or
third-party packages). It compiles from source in a temporary
directory, checks deterministic count logs, regenerates the two
witnesses and verifies every declared closure. Typical run time
is under a minute on the research machine. SHA256SUMS identifies
the frozen package files. The exact oriented duplicate embeddings
are checked separately rather than relying on identity of their
labels.
