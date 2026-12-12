# Clean strands: exact small-width exclusion and private-incidence budget

Let A be a set of high vertices of a graph of minimum degree
three, H its degree-at-least-four vertices, and M the auxiliary
graph on H of Ducoffe–Dumitru (one edge for a cubic vertex with
two high neighbors, at most one per pair). Assume M[A] is simple
and 2-degenerate. Write k=sum_A (d_G-d_{M[A]}). Number the vertices
of M[A] in reverse degeneracy order, so each vertex has at most
two neighbors strictly earlier. For a prefix P and complement S
of this order put
  Delta_P=2|P|-e(M[P]),
  E_P=sum_P(d_G-4),
  k_P=sum_P(d_G-d_{M[A]}).
Write Delta, E for the whole A values.

The exact frontier count is
  w(P)=2Delta_P+E_P-k_P.
This follows by subtracting twice the internal edge count from
the sum of M[A] degrees on P. Further k=2Delta+E since the final
cut has width zero. Each Delta_P is nondecreasing along the order,
increasing by 2 minus the earlier-neighbor count. Thus w(P)<=k,
and more strongly w(P)<=k-k_P-E_S. No bound on the individual
ambient degrees is required. If M has no C4 and |A|>=6, then the
initial six-vertex prefix has at most seven edges, so Delta>=5 and
k>=10 (prefix6.py is a tiny independent exact arithmetic control).
Vertices whose full M[A] degree is not four number at most k+E:
each must have positive private incidence or positive ambient degree
excess. Vertices with fewer than two earlier neighbors number at
most Delta. Thus at most k+E+Delta=2k-Delta vertices are not clean.

## Bounded-width theorem

In a clean consecutive run every next vertex has two earlier
distinct source vertices and two later neighbors. Regard each
crossing edge as a live stub indexed by its earlier endpoint.
Each move consumes one stub at each of two distinct sources and
emits two stubs at the new source, so the total w is constant
through the run. Do not assume two or fewer stubs per initial
source; the starting frontier may involve vertices from outside
the clean region.

If w<=6 and M has no C4 or C8, the run has at most ten vertices.
In fact sharp abstract maximum run lengths at start widths
1,2,3,4,5,6 are 0,1,3,5,8,10. For w<=4, C4 alone suffices.
In the actual full graph G, any M C4 or C8 gives respectively
C8 or C16 by replacing each M edge by its distinct two-edge arc
through the cubic midpoint.

One can ignore ALL edges already present at the start of a run,
keeping the initial source vertices isolated except for their
future stubs. This only removes potential short cycles. Up to a
permutation of initial source labels, their multiplicities are
an integer partition of w. New source order can then be indexed
by time of insertion. For each step enumerate EVERY pair of
distinct sources with remaining stubs and insert the new vertex
adjacent to those sources. Any first C4 or C8 must contain the new
vertex because no other edge is inserted. Equivalently it appears
iff the old graph has a simple path of length 2 or 6 between its
two chosen sources.

The full replay counts all accepted prefixes without quotienting
by symmetries midway. The optimized checker enumerates the old
paths with an adjacency bitset; the independent checker instead
inserts the actual new vertex first and enumerates simple cycles
through that vertex in a vector-of-lists graph. Both rebuild each
initial graph as empty and agree exactly for w=6:
  11 49 327 2078 11529 55058 226296 787108 1909116 2046252 294480 0
at depths 0..11. Since any longer run has an 11-step prefix,
nothing about deeper search, arbitrary word periodicity, or a C16
constraint on M is needed. For w<=5, Python exhaustive controls
include both the unpruned direct graph enumeration and a second
search that retains only the radius-three neighborhood of live
sources. Every old length-six test path is within radius three
of one of its endpoints; deleted vertices cannot move closer
later as all insertions touch only live sources.

Note that w<=k does NOT imply that w<=6 in nontrivial large
configurations: for |A|>=6, k is already at least ten. The
result excludes thin runs, not every bounded private-incidence
instance. Width seven was not closed.

## Finite-local barrier at a fixed budget depending on cutoff

For each fixed R there are arbitrarily long clean strips and
a common finite bound on k with no dyadic cycle of length <=R.
No assertion is made for unbounded cycle lengths.

For clarity, take a fixed circular ell-layer base graph B (ell>=3),
with two independent 2-edge channels between each consecutive
pair of high sites, including the wrap, and a connected finite
s-sheet cover of B of girth >2R. Finite high-girth covers exist by
separating finitely many nontrivial reduced free words in a finite
group; one elementary construction uses the finite word ball and
extends each generator's partial shifts to permutations, taking
the regular action of the image group. For t a multiple of ell,
the corresponding t-layer circular base covers B. Pull the
fixed high-girth cover back to the t-layer base, and take any
connected component. A component is itself a cover of the t-layer
base with s'<=s sheets, and its girth is still >2R (a simple cycle
projects to a cyclically nonbacktracking closed walk).

Lengthen both lifted wrap channel types from length 2 to length 3
with one extra subdivision on each. At each nonlast high connect
the midpoints of its two outgoing forward channels by an extra
edge; each is in exactly one such pair. At each end high connect
its two wrap arms by an extra edge. There are exactly two such
arms per end high and each belongs to only one of those pairs.
Every extra edge has a corresponding two-edge path at its high,
and these paths are edge-disjoint. For a simple cycle of length
<=R replace extra edges by those paths. Its support uses at most
2R edges and is a forest in the already high-girth cover graph.
Modulo two the resulting walk is zero; hence the original cycle
is a sum of edge-disjoint individual triangles, and simplicity
makes it just one triangle.

In the resulting cubic/high graph the M auxiliary is the
open chain deleting the wrap paths, and the four wrap arms per
sheet are exactly the vertices with one high neighbor. So for the
whole high set k=4s'<=4s. Listing highs layer by layer gives
constant width 2s' and clean vertices on all intermediate layers.
Taking unbounded t gives unbounded clean run length at this
fixed bound on k. This is an extension of the finite-local
barrier, not a defeat of a cutoff depending on k or an
Erdos–Gyarfas counterexample.

Prior: https://arxiv.org/html/2609.28594v1 (doubling and the
high/cubic setup). The new claims concern the exact cut count,
the w<=6 finite calculation and the finite-local budget scope.
No Lean or unrestricted dyadic claim.

## Conditional density when every clean run is thin

Assume the usual minimum-order candidate setup of Ducoffe–Dumitru,
with independent high set H and exactly one auxiliary edge per cubic
vertex with two high neighbors. Set A=H and h=|H|. Suppose h>0 and there
exists a reverse-degeneracy order in which every clean run has width at
most six. If d is the dirty count, the first and last positions are
dirty (no earlier neighbors or no later neighbors, respectively).
Thus there are at most d-1 nonempty clean runs of length at most ten:
h+10 <= 11d. With E the ambient-degree excess, k=2Delta+E gives
2d <= 3k+E, using the dirty-count bound above. The high-to-cubic
incidence equality is 2*l=4*h+2*l0+k+E, with l the number of cubic
vertices, l0 those with zero high neighbors, and k=l1.
Together these imply 100*l >= 67*(h+l)+10. This is conditional on the
clean widths of that particular order; arbitrary finite cutwidth and
the general conjecture are not settled. Ordinary Lean checks the two
arithmetic implications in ConditionalDensity.lean, not the clean-run
enumeration or the candidate reduction.
