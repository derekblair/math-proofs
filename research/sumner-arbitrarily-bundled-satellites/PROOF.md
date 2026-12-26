# Arbitrarily bundled inward satellites at order 2n−s−3

Let the oriented tree have one hub, d leaves pointing into the hub,
r children that the hub points into, and s additional leaves called
satellites. Each satellite points into one of the r children, with
arbitrary multiplicities. The source order is n=d+r+s+1.

**Theorem.** If s≥1, r≥s, and 6d≥7s, every tournament on at least
2n−s−3 vertices has an injective arc-preserving copy of this tree.
This is a restricted many-leaf family, not the full Sumner
conjecture or a claim of sharpness. For comparison the companion
[Lean theorem](../sumner-two-satellites-lean/README.md) works with two satellites, d≥3, and r≥2.

Write Ω for the tournament vertex set, H for vertices with
indegree at most d−1, and L for the rest. Every tournament of
order k has total indegree k(k−1)/2, and at least one indegree and
one outdegree at least the ceiling of (k−1)/2. Applying the total
inside H gives h=|H|≤2d−1, hence |L|≥2r+s.

## A pivot with many high successors

Suppose p∈L has at least r+s successors in L. For each child that
receives a positive number t of satellites, a tournament on at
least 2t vertices contains an inward star on t+1 vertices: choose
a vertex of indegree at least t and t of its predecessors.
Choose these stars successively inside the available successors
of p. If r' children and s' satellites are unassigned, the unused
pool has at least r'+s' vertices and r'≥s'. A star with t>0 can
therefore be placed since r'+s'≥2t. Removing its t+1 vertices
preserves both invariants because r' falls by one and s' by t.
Only after all positive stars are in place, assign the children
with no satellites. The d predecessors of p needed for the
leaves are disjoint from every used successor. This gives an
embedding respecting all incidences.

## The complementary degree regime

Assume every vertex in L has internal outdegree at most r+s−1.
Averaging inside L gives |L|≤2r+2s−1. Put h=2d−δ. The host lower
bound |Ω|≥2d+2r+s−1 and the bounds on h and |L| show
1≤δ≤s and |L|≥2r+s−1+δ. Every vertex in L has at least
r+δ−1 internal predecessors, by subtracting the outdegree cap
from |L|−1.

The number of arcs from L into H is at most

    h(d−1) − h(h−1)/2 = h(δ−1)/2,

since each vertex of H has total indegree at most d−1. Call a
vertex of L good if it has at least

    max(s, d+s−r−δ+1)

predecessors in H. By r≥s, each bad vertex has at least

    min(h−s+1, d)

outgoing arcs into H. This follows by subtracting the largest
possible bad indegree, one below the good threshold, from h.
The counted outgoing arcs from distinct bad vertices are
disjoint.

If δ=1, there are no arcs from L to H; all vertices of L are
good because h≥d,s. If δ≥2 and the minimum bad cost is d,
the number of bad vertices is less than δ−1. In the other case,
h≥4s/3 from 6d≥7s and δ≤s. The inequality

    h(δ+2s−1) ≥ 2(δ+s−1)(s−1)

then follows: after multiplying by 3 and replacing 3h by 4s,
the difference is at least 2s²+8s−6+(6−2s)δ, positive for
s≤3, and at least 14s−6 for s≥4 using δ≤s. Rearranging gives

    h(δ−1)/2 ≤ (δ+s−1)(h−s+1).

Thus in all cases at most δ+s−1 vertices of L are bad. There
are at least 2r good vertices. Average their outdegrees to find
a good pivot p with r good successors, and assign the children
to those successors. Assign all satellites one at a time in H:
each child has at least s predecessors there, so fewer than s
earlier assignments cannot exhaust its choices. Finally p has
at least d+s predecessors in the whole tournament, since it
has at least r+δ−1 in L and satisfies the good threshold in H.
Removing all satellite images leaves at least d predecessors
to fill the incoming leaves, none of which is a selected child.

The argument is independent of the host size once it meets
the threshold. It uses no previous computer-assisted census.
The companion checker sweeps normalized integer score profiles
as a sanity check, not as a substitute for the proof. The
general parameterized statement in this note has not been
checked in Lean. No priority is claimed.

Adjacent literature: [Mycroft–Naia](https://arxiv.org/abs/1609.03393)
studies unavoidable random/nice trees and cites directed double-star
lower bounds, which have a different arc pattern. The
[general finite result](https://arxiv.org/abs/2608.11667)
does not specialize to this smaller host bound. The
[order-sixteen finite verification](https://zenodo.org/records/24663659)
has a different host threshold and arbitrary tree shape.
