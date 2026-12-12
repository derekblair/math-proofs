# Exact tournament order for leaf-rich hubs with inward-attached branches

Let a hub p have d incoming leaves and r outgoing children. At each
child q attach a forest of rooted trees, by an arc from each component's
root into q. The s≥1 vertices in these attached forests are counted
apart from the hub, its d incoming leaves, and its r children. There is
no bound on depth in the latter two rows below and the attachments may
be distributed arbitrarily among the children. The source has
n=d+r+s+1 vertices.

**Theorem.** For every source in a row of this table, its exact
unavoidability order is 2d+2r−1 = 2n−2s−3.

| Type of attached component | Sufficient d | Sufficient r |
|---|---:|---:|
| Single vertices (bundled inward leaves) | max(2,2s−1) | 2s−1 |
| Inward arborescences rooted at their sinks | max(2,s+max(s,2s−2)−1) | 2s−1 |
| Arbitrarily oriented rooted trees | max(2,s+max(s,3s−3)−1) | 2s |

The cases with arbitrary depth use published smaller-tree embedding
theorems. The first row uses only score sums and the elementary
existence of an inward star in a tournament of twice its leaf count.
No result for general oriented trees or priority is asserted. The
proof below is written, not yet checked in Lean.

## Lower bound: an obstruction depending only on the hub

A regular tournament exists at every positive odd order (orient
cyclic differences 1 through (m−1)/2 in the forward direction
for odd order m). Put a regular tournament on 2d−1 vertices before a regular
tournament on 2r−1 vertices, orienting every cross arc from first to
second. Every vertex in the first block has indegree d−1; every vertex
in the second block has outdegree r−1. No vertex can be the hub of
even the undecorated tree. Thus 2d+2r−2 fails for every listed source.

## Upper bound: a score cut with two packing regimes

Let the host have at least 2d+2r−1 vertices. Let H be the vertices
with indegree less than d, h=|H|, and L the remaining vertices.
The internal H score sum gives h≤2d−1. In fact for all H,
including the empty case, this follows from h(h−1)/2≤h(d−1).
Fix the row constants (λ,K) as follows:
- Singletons: λ=2, K=s.
- Inward arborescences: λ=2, K=max(s,2s−2).
- Arbitrary orientations: λ=3, K=max(s,3s−3).

These thresholds ensure r≥(λ−1)s, r≥2s−1, and
d≥max(2,s+K−1) in every row. A nonempty child with t>0 attached
vertices, including the child itself, embeds in every tournament on
λt vertices. For singletons this is the elementary inward-star score
bound. For in-arborescences it follows from the 2m−2 arborescence
bound at m=t+1 (reverse arcs if needed). For arbitrary orientations
it follows from El Sahili's 3m−3 bound.

Suppose p∈L has at least r+s successors in L. Pack the decorated
children, starting with those having at least one attached vertex, in
these successors. With r' children and s' decoration vertices still
to pack, the available pool has at least r'+s' vertices, and
r'≥(λ−1)s'. If the next child has t>0 attached vertices the pool
has at least λt vertices. Embed that whole child tree and remove its
t+1 images. The two invariants persist: the child quota drops by one
and the attachment quota by t≥1. Once no decorations remain, place
all remaining children freely. The d incoming leaves can be assigned
among predecessors of p, disjoint from the used successors.

Otherwise, every vertex in L has at most r+s−1 internal successors,
so |L|≤2r+2s−1 by score averaging. Write h=2d−δ. Now 1≤δ≤2s,
and |L|≥2r−1+δ. In particular every vertex of L has at least
r+δ−s−1 internal predecessors. The total number of arcs from L into H
is at most h(δ−1)/2, by subtracting H's internal score sum from h(d−1).

Call a vertex in L good if it has at least
G=max(K,d+2s−r−δ+1) predecessors in H. For δ=1 no arc from
L into H is possible, and every L vertex is good: h=2d−1 is at
least K and at least d+1, and the second threshold is at most d+1
by r≥2s−1. For δ≥2 a bad vertex has at least
min(h−K+1,d−2s+r) outgoing arcs into H. Both terms are at least h/2.
Indeed h≥2d−2s≥2K−2, and d−2s+r≥d−1≥h/2. Since counted arcs
from distinct bad vertices are disjoint, at most δ−1 vertices are
bad; h is positive here (d≥2 for s=1; d≥2s−1 for s≥2).

Thus at least 2r vertices in L are good, and their induced
tournament has a pivot p with at least r good successors. Assign
the children to those successors. Every child has at least K
predecessors in H. To place any given rooted component of size
u≤s, at most s−u other attachment vertices have been placed in
H, leaving at least K−s+u compatible seats. For leaves u=1
and this bound is one. In the arborescence row this is at least
max(1,2u−2), and in the arbitrary row at least max(1,3u−3), by
the choice of K and u≤s. Hence we can embed the whole component
in these seats. Its chosen root automatically points into the
designated child. Repeat for all components. The pivot's initial
indegree is at least d+s, from its r+δ−s−1 predecessors in L
and its H threshold. Its chosen children are successors, and
deleting all s attachment images from the predecessor pool
leaves at least d vertices for the hub's incoming leaves.
All chosen images are distinct and the required arcs hold.

## Published inputs and check

For the 2m−2 bound see Havet–Thomassé's median-order result as
stated and derived by [Dross–Havet, §3](https://arxiv.org/pdf/1812.05167).
For the 3m−3 bound see A. El Sahili, *Trees in tournaments*, JCT B
92 (2004), 183–187, also stated in
[Mycroft–Naia, §3](https://arxiv.org/pdf/1609.03393).
The regular two-block obstruction is the familiar hub/pivot
construction, closely related to the double-star example in
Mycroft–Naia §7; the present upper bound gives a match for all the
listed sources. The scoped [Lean two-satellite theorem](../sumner-two-satellites-lean/README.md)
and [wider-range nonoptimal bundle bound](../sumner-arbitrarily-bundled-satellites/PROOF.md)
are separate, neither a prerequisite for this proof.

Run `python3 -B check.py | diff - REPLAY.log` for a bounded
independent exact integer sweep of the normalized score cut and
the packing inequalities. Replay is not a Lean check or a
certificate for prior-work novelty.
