# Unbounded treewidth in shortest-path event SCCs at fixed k

**Result.** For every integer s >= 2 there is a positive-integer
directed k-DSP input with k=4, exact overlap C4, and a disjoint
witness whose event precedence graph is a single SCC containing
an s-by-s grid minor. With eight extra demands the original
overlap stays unicyclic, the core witness is forced in every
solution, and every shared site is individually optional in
every support that owns it. The SCC therefore has unbounded
undirected treewidth even when the number of labels is fixed
and all witnesses are considered in this unicyclic case.

This is a barrier to treating these SCCs by a width bound
depending only on k. It is not a lower bound on k-DSP itself.
In fact the input graph of this construction is a DAG. Joint
preprocessing of auxiliary labels may also remove the obstacle.

## Exact native construction

Set n=s^2, and take four cyclically indexed interface tracks
e_0,...,e_3. Each track has levels t=0,...,n-1, with two distinct
physical vertices at every level, one for each designated
owner i,i+1 of e_i. A vertex of owner i on e_i is its outgoing
site, and one of owner i on e_(i-1) is its incoming site.
The four designated physical paths are disjoint.

Use even label forward and odd label reverse base orientations.
Along label i=1,2,3, list alternating incoming e_(i-1),t and
outgoing e_i,t in increasing t. For label 0, list incoming
e_3,0,...,e_3,s-1, then pair incoming e_3,t with outgoing
e_0,t-s for t=s,...,n-1, followed by outgoing
e_0,n-s,...,e_0,n-1. In native orientation each of these words
is a directed path with private endpoints and all unit arcs,
length D=2n+1.

For every competitor site v on the other owner's path at
one of i's two seams, add exactly one spoke route s_i→v→t_i.
Give its first arc length equal to the native position of the
site on i's own path at that same seam/level, and give its
second arc the complementary length to D. All these weights
are positive integers. A route s_i to t_i is either native,
a direct two-edge spoke, or a spoke with a detour along a
foreign native chain. Such a detour strictly increases length
relative to D: lengths assigned to the entry and exit sites
are decreasing along foreign native direction because the
owners are oppositely base-oriented and each visits the levels
of a shared seam in increasing base order. The actual foreign
chain segment also adds positive length. Main paths meet
only at spokes from private sources or to private sinks, so
no additional kind of route exists. This proves the exact
supports and all native path lengths; every core label has
2n+1 shortest paths (one own path and 2n direct spokes).

At a seam level, each of the two labels' actual distances
is the same at its own vertex and its competitor's vertex:
it is the position of its own site. Thus the pair difference
ties at the two sites, merging them into one actual event.
The signed difference (even distance minus odd distance)
strictly increases with t on each seam. No other levels
tie. Neither support has a mandatory shared site, because
it can avoid any own site by using a spoke, and avoid any
competitor site by using its own path.

## SCC, grid minor, and forced core

The event graph contains each track's forward path, the
zero-shift arcs (e_i,t) to (e_(i+1),t) for i=0,1,2, and
the backward-wrap arcs (e_3,t) to (e_0,t-s) for t>=s.
From (e_0,0) one reaches every event by track progress then
zero links. Conversely from any event move to e_3 and,
if needed, raise t to at least s. Wrap subtracts s; repeat
until below s, then go to the level s and wrap to zero.
So all 4n events form one SCC. Ignoring orientation,
contract each level's zero-shift chain to vertex t. The
result contains all row-major grid edges with index
differences 1 within a row and s between rows. Discard
extras. For an elementary lower bound, each grid row joined to each
column forms a connected cross. All crosses intersect pairwise.
Their bag subtrees in any tree decomposition therefore meet
pairwise and have a common bag by the tree Helly property.
This bag hits every cross and has at least s vertices: a
smaller set leaves both a row and a column unhit. Hence
treewidth is at least s-1.

To force the core paths, use the [guard and escape gadget](../cycle-scc/guarded/FORCED-WITNESS.md).
Here every alternate departure from a core path is at
its private source, so there is one guard group and one
inner demand per label, rather than two. One extra outer
demand per group forces the guards jointly without making
any guard individually mandatory. The graph of exact
support overlaps is C4 with four attached length-two
branches. Each core label must choose its native path in
every solution, so all 16 possible auxiliary choices
induce the same core event SCC. Guard and escape events
do not meet core events in the chosen paths; scaling
retains the complete core event graph. Old core distance
orders are unchanged. In both cases the ambient graph is
acyclic: after entering any main chain, only a later vertex
on that chain or a private sink can be reached. Guard
chains precede entry into any main chain, and separate
escape paths end at private sinks.

## Replay and limits

`python3 construct.py` uses only the standard library. It
constructs the graphs without optimization and independently
recomputes exact shortest supports, path counts, overlap
and individual mandatory sites; verifies the full SCC; and
checks branch sets and edges giving the grid minor. Replayed
through s=50 (10,000 core events, including the forced variant). The
argument for arbitrary s is paper, not a Lean formalization.
There is no claim that every original bare-C4 witness is
hard, nor that a different event representation is impossible.
