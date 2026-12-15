# Degree 8: spanning matching reduction

This continues [DEGREE8-FOUR-OLD.md](DEGREE8-FOUR-OLD.md).
It closes the seven-old and last six-old cases. Together
with the earlier packets this proves the sharp bound
7Δ−21 for every Δ≥8 by paper and exact finite replay.
Degree 7 and full Lean verification remain open.

## Projection of seven disjoint H-edges

Tutte–Berge equality says the matching number is the old
set size plus the sum of interior component indices. For
seven old vertices the interior H graph is edgeless; a
maximum matching has one spoke from each old to a distinct
peripheral vertex. In the remaining six-old case the only
positive component is a triangle. A matching of size seven
then has one triangle edge and six spokes to distinct
exterior vertices, at most one of them using the triangle's
remaining vertex. It has no old-old edge: such an edge
would occupy two old vertices but increase matching size
by only one. Relabel the triangle to fix the internal
matching edge.

Retain the exact ambient old chart, the triangle if present,
and these seven H-edges. This initial projection is C8-free
(any triangle attaches via at most one of the known edges).
For each pair of matching edges not already joined, branch on
one actual possible bridge, without adding missing old edges.
Different edge pairs give different sets of candidate bridges
because the matching endpoints are disjoint. As each bridge
is inserted, reject if an endpoint saturates or the endpoints
already have a simple length-seven path. This exhausts every
actual completion's choices while allowing extra relaxations.

For seven olds the weak weighted filter leaves 71 graphs;
only six admit this matching projection. For six olds with
the triangle, 65,204 weak labeled weighted rows span 13,878
labeled old graphs, 87 tested relabeling representatives.
Only six survive. In each list a surviving chart consists of
one clique and isolated vertices. The seven-old clique sizes
are 0,2,3,4,5,6. The six-old clique sizes are the same.

## Seven old vertices

Among the ambient old nonedges, augment the exclusive
bound: a length-five old path across a missing pair forces
one exclusive side empty, since otherwise the cross edge
between their two true exclusive H-neighbors closes a C8.
An old path of length three forces at least one exclusive
side to have size at most one, by the alternating length-five
exterior path on two exclusive vertices on each side.
An old path of length six forbids all common ambient
neighbors. These improve the earlier tree and cycle bounds.
The exact weights can always be padded without exceeding
the degree cap, since the sum of per-old slack capacities
is at least the required total slack.

Rerun the weighted test for each of the six charts with each
possible number b of lost old H-edges. The actual slack
budget is m_complement-1-b, where m_complement is the number
of old nonedges. The rerun checks 943,598 weighted rows and
leaves 2,424 before grouping by the full permutations of
the clique and isolate classes.

For K6 the old H-core retains at least ten edges and the
isolated old has at least three H-neighbors. For K5 at most
one core edge can be lost on surviving rows; a richest
isolate has at least two H-neighbors (combined stock of
both isolates is at least six). In either case, each of
those peripheral H-neighbors of the isolate needs its core
contacts to cover every core H-edge. More than k-1 edges in
the H-core force at least two contacts per petal, since one
vertex covers at most k-1 edges. Choose distinct core
contacts for two different petals, and join them by a
length-four simple path in the ambient clique. This yields a
C8 through the isolate.

For the four smaller cores, fix a richest old isolate q.
Let S be its full ambient exterior neighborhood and Q its
true H-neighbors. Enumerate their sizes and retain the
actual G-contacts from every other old x into S, imposing
the earlier pair lower bound and the exact ambient old
degree cap. If A_x is this contact mask, any true H-neighbor
p of x outside S must be adjacent in G to every point of
Q minus A_x: otherwise xp and the corresponding q-spoke
would have no bridge. These forced edges hold because
qx is missing and p is outside S. At least
max(0,L_x-|A_x|) distinct H-neighbors can be retained in
that test, where L_x is the padded lower bound (also at
least one by matching). Such a test can be performed for
each x separately or for a pair when distinct representatives
are guaranteed. Also every point of Q must collectively
cover each retained old H-edge through one endpoint:
the point must be adjacent to one of its endpoints,
since q is old-isolated. The solver checks these requirements
for all possible placements of the b lost edges.

When two vertices of S have equal current neighborhoods
and agree on membership in Q, swapping them preserves the
whole retained prefix. The insertion test uses one canonical
prefix of each resulting group for the contact row of x.
No edges inside S are assumed to be absent in the actual G;
they are omitted from this projection. All 4,50,4,56
weighted keys at clique sizes 0,2,3,4 are excluded.

## Six old vertices with the triangle

The identity is |E(H)|=48+3-m-b-sum r_x, where m now
counts ambient old edges. For the six surviving charts,
the exact weak generator can be run with effective
interior cap 3-b (only its arithmetic budget uses this
parameter). This pairs each weak row with the actual
number b of lost edges instead of padding as if b were
zero. The old and triangle contact tests, distinct-petal
projections and missing-pair disjunction from DEGREE8-PARTIAL
then exclude K3, K4, K5 and K6 completely. In the stated
relaxation one row survives for the edgeless old chart and
eleven for K2 with isolates. These two charts both have an
isolated old, so use the anchor argument below.

Retain all ambient old contacts into the triangle J as above.
Fix a richest isolated old q, let S be its entire ambient
peripheral row outside J and U, and let Q be its true H
subset. Enumerate sizes and every ambient old/triangle
contact mask of every point in S. For each point in Q,
its triangle mask together with q's mask covers J, and
its old contacts cover the retained old H-edges. Keep
the actual edge from q to each point of S. The old common
lower bound loses at most the overlap of two J masks
when restricted to these peripheral points.

For another old x, subtract its contacts into J and S from
the padded exterior lower bound. For every necessarily
remaining peripheral H-neighbor of x, keep its H-spoke,
its actual J mask (which with x's mask covers J), and
the forced edges to each point of Q not adjacent to x.
The force comes from the same disjoint-spoke argument as
in the seven-old case, since the peripheral vertices lie
outside S and J. Testing each x separately only relaxes
the full problem. At all insertions preserve the maximum
degree and forbid C8. Ordering the full masks within
the two Q-membership groups freely relabels equivalent
vertices. The first old contact row can be canonicalized up
to the triangle permutation, and when the old chart is
edgeless, consecutive equal-weight olds can be ordered by
their J masks. These relabelings preserve full coverage.

The last anchor pass excludes the one edgeless row and
all 12 K2 rows (including the one already excluded by
the earlier relaxation). All degree-8 cases now close.

## Replay

Compile the corresponding *_degree8.cpp sources with
C++17 and assertions enabled. For example, use each source's
basename without the extension as its executable name.

```sh
./seven_old_closures_degree8 run >/tmp/c8-7weak
./seven_old_matching_degree8 </tmp/c8-7weak
./seven_old_matching_budget_degree8 run >/tmp/c8-7budget
for k in 0 2 3 4; do ./seven_old_anchor_degree8 "$k" </tmp/c8-7budget; done

./small_cover_boost 6 8 3 -1 all >/tmp/c8-6weak
./six_old_matching_degree8 </tmp/c8-6weak
for b in $(seq 0 15); do
  ./six_old_focused_boost_degree8 6 8 "$((3-b))" -1 all >"/tmp/c8-6budget.$b"
done
for M in 0 1 35 615 5871 32767; do
  awk -v k="$M" '$1=="W" && $5==k' /tmp/c8-6budget.* |
    ./six_old_budget_ports_degree8 3 3 8
done
for M in 0 1; do
  awk -v k="$M" '$1=="W" && $5==k' /tmp/c8-6budget.* |
    ./six_old_anchor_degree8 3 3 8
done
```

[Compact replay log](degree8-matching.log).
