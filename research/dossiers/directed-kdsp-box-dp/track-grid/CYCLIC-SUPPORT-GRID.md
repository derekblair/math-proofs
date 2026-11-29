# A grid minor inside a physical shortest-support SCC

The previous track-grid construction had large **event** SCCs, but the input
graph was acyclic. Here the same native witnesses and seam event grids survive
in a graph whose **physical union of shortest-path supports** has an SCC
containing a grid of unbounded width. In the protected version there are twelve
demands, their support-overlap graph is unicyclic, no shared vertex is mandatory
for either of its owners, and all disjoint shortest witness tuples have the
same four core paths. The result concerns preprocessing by physical SCCs and
treewidth, not a lower bound for the disjoint-shortest-path problem.

## Construction and shortest supports

Use the four tracks and spokes in [the original construction](UNBOUNDED-TREEWIDTH.md).
Write n=s², q=s+2 and s≥12. At seam e, write L_e(t) for the site
on P_e (bit 0), and R_e(t) for the site on P_{e+1} (bit 1). Indices
of track owners are modulo four. Use the original positions as distances
on their owning tracks and at same-seam partner sites. In the interior the
position table, indexed by site rather than by demand, is:

| Site | L_0(t) | R_0(t) | L_1(t) | R_1(t) | L_2(t) | R_2(t) | L_3(t) | R_3(t) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Position | 2t+s+2 | 2n−2t | 2n−2t−1 | 2t+1 | 2t+2 | 2n−2t | 2n−2t−1 | 2t−s+1 |

* Even e: join R_e(t) and L_e(t+1) by two reciprocal arcs of length 2,
  for 2s ≤ t < n−2s.
* Odd e: join R_e(t+q) and L_e(t) by two reciprocal arcs of length 2q,
  for 3s ≤ t ≤ n−3s−q.

Each arc is assigned to its receiving track owner. For that owner its
increase in original rank, using the partner rank at the foreign site,
is exactly its length. For its other participating owner it decreases
the rank by the same amount.

For any label i, build a feasible distance potential as follows. On P_i
use native positions. On either neighbor track pin all its shared sites
to their partner positions in P_i. Along each neighbor track the pins
decrease because the two native orientations along the shared seam are
opposite. Interpolate linearly in native positions and use constant
tails. Each short bridge on the even seam not incident to i has one
endpoint on a neighbor and one on the nonneighbor. Pin the nonneighbor
endpoint to that neighbor midpoint. The pinned values on the nonneighbor
increase by exactly one per native position between pins (two per
consecutive short bridge); this follows from the interior position table,
including when P_0 is one of the tracks. Interpolate with constant tails
there too. Native arcs thus have potential increase at most 1, with
strict inequality on either neighbor's native arcs. At the source and
target of i use 0 and 2n+1; its spokes are tight by the pinned values.
Other sources are unreachable and other sinks cannot occur on an
i-source to i-target path, so their arcs need not satisfy this potential.

On a short bridge both spectators have equal potentials at its ends.
For a long bridge write a=R_e(t+q), b=L_e(t), and x=t+q. Its endpoint
values for the two spectators, from the same position table and midpoint
rule, are:

| Seam | Spectator | f(a) | f(b) | f(b)−f(a) |
|---|---:|---:|---:|---:|
| 1 | 0 | 2x−s−3 | 2t+s+3 | 2 |
| 1 | 3 | 2n−2x+1 | 2n−2s−2t−5 | −2 |
| 3 | 1 | 2n−2(x−s)+1 | 2n−2t−5 | −2 |
| 3 | 2 | 2x−2s−3 | 2t+3 | 2 |

The long bridges lie strictly inside the interpolation range. Thus every
new arc is tight only for its assigned label. A shortest path uses only
tight arcs: it can start on its own track or take a source spoke to a pinned
neighbor vertex. From a neighbor vertex the foreign native arcs are
strictly slack, so the only tight continuations are an i-spoke to the
target or an assigned new arc into P_i. From P_i all tight internal arcs
stay there. The nonneighbor cannot occur on a shortest path, even though
some of its own native arcs can be tight for i. Conversely every assigned
new arc is on a shortest path via the old spoke to its tail and the native
suffix from its head. Consequently the shortest support vertex sets,
shared vertices, native witness paths, seam potential values, and original
event graph are unchanged. There are additional arcs in the physical
supports, but no unintended shortest-support arc.

The protection gadget in the original construction multiplies each
core arc weight by 2n+4 and subdivides all source spokes into guard sites.
Its proof applies unchanged: new arcs never leave a source or a guard,
and all newly introduced core shortest alternatives still start at a
source spoke. Every blocker must choose one of x,y, so its associated
escape demand must use the entire guard chain. This blocks all source
spokes simultaneously and forces all four native paths. Exactly 16
protected disjoint tuples remain (four independent blocker choices).
Every old shared site still has alternatives in each individual support.

## Physical SCC and minor

For each short-bridge level t use the four-site connected branch groups

* A_t: L_1(t), R_0(t), L_0(t+1), R_3(t+s+1);
* B_t: L_3(t), R_2(t), L_2(t+1), R_1(t+1).

In each group, listed neighbors are adjacent via a native arc (in either
direction) or a short bridge. Groups are pairwise disjoint. Between
consecutive A groups, forward steps along P_0 and backward steps along P_1
give reachability in both directions between their short-bridge endpoints;
each step uses the intervening site of the corresponding group. The
analogous P_2/P_3 paths work for the B groups. Intermediate native sites
are in these SCCs for all levels strictly inside the short-bridge range,
since each lies between two joined short-bridge endpoints on its track.
A reciprocal long bridge unites the A and B SCCs.

An odd seam-1 bridge connects A_t to B_(t+q−1).
An odd seam-3 bridge connects B_t to A_(t+q−s−1)=A_(t+1).
Use C_t=A_t∪B_(t−1) as one connected branch set via seam 3, for
3s+1 ≤ t ≤ n−3s−q+1. These branch sets lie in the physical
shortest-support SCC. Native edges give adjacency C_t--C_(t+1);
long seam-1 bridges give C_t--C_(t+q) whenever both are in the interval.
There are n−6s−q+1 ≥ (s−10)q levels. Taking the first (s−10)q
branch sets and deleting row-wrap edges yields the (s−10)-by-q grid
minor. The connected row/column crosses give a bramble of order at
least s−10, so physical SCC treewidth is at least s−11.

## Reproduction and limits

Run `python cyclic_scc.py 12 16 30 50` alongside `construct.py`.
The standard-library replay checks exact potentials, integer Dijkstra
shortest supports, vertex mandatory status, the physical SCC, and
every edge of the claimed grid minor in both families. At s=50 the
protected instance has 40,032 vertices and 117,832 arcs; its physical
SCC has 18,396 vertices and contains a 40-by-52 grid minor. This is
a parametric paper construction with exact finite replay, not an
end-to-end Lean proof or resolution of the unrestricted complexity
question. In particular it does not rule out preprocessing beyond
SCC contraction, or algorithms that do not pay for physical treewidth.
