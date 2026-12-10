# Exact simple-cycle lengths from the cutwidth order

The structural bound in [DEFECT-CUTWIDTH.md](DEFECT-CUTWIDTH.md)
gives a concrete width parameter for near-2/3 cubic minimal
counterexamples. This companion is a deterministic cycle detector
given a vertex order. It is not an order finder, a finite size
bound, or a priority claim for frontier dynamic programming.

Expose all incoming edges when the later endpoint enters the order.
At a vertex boundary of a cutwidth-w order, at most w processed
vertices can still see an unprocessed vertex (charge each a distinct
crossing edge). During one insertion there is at most one additional
vertex awaiting processing. In each dynamic state remember the
already selected degree-two vertices of this frontier, plus a
matching pairing the two degree-one endpoints of each open path.
A bitset records all selected edge counts for that state.

Skip or add an incoming edge. It starts a new path, extends one
path, or joins two different paths, respectively according to
whether zero, one or two of its endpoints already have selected
degree one. Never use a saturated vertex. The exceptional case
of joining the two endpoints of one path closes one cycle: record
the resulting bitset only when no other paths remain, and do not
keep the closed state. All later edges would be skipped in that
witness. Forget a frontier vertex only if its selected degree is
zero or two. The invariant is that the chosen edges are an
otherwise acyclic union of vertex-disjoint open paths; every simple
cycle's edge choices satisfy it up to the final edge. Thus the
resulting mask is exactly the set of lengths of all simple cycles.

There are 2^{O(w log(w+1))} frontier states. With word width W, work
is O((n+m)*ceil((n+1)/W)*2^{O(w log(w+1))}) packed-word operations
and width-dependent state storage plus one bitset per frontier
state. Intersect the output mask with powers of two. This gives an
exact verification tool conditional on a supplied order, not a
size cutoff or a faster algorithm for arbitrary graphs.

Run `python3 cycle_width.py`. It cross-checks 1,100 small graphs
with a literal simple-cycle enumerator and five ladders, with
4,096 vertices and seven peak states in the largest ladder. For
a 2×k ladder the exact length set used as oracle is all even
lengths from 4 to 2k: contiguous subladders give every required
perimeter, and bipartiteness and order exclude any other length.
