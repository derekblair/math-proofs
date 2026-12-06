# Order seventeen: deterministic rootless leaf-stratum capacity certificates

This packet proves only the listed leaf strata for **every 32-tournament**.
It does not infer a smaller host from a larger one, assume a full sharp
order-17 theorem, or assert an end-to-end Lean proof.

## Enumeration and the heart

Every finite rooted tree is a multiset of smaller rooted trees, summing to
one less than its order; generate these inductively with a fixed ordering on
rooted subtree keys. Collapse root choices by taking the least AHU word over
all roots of an underlying graph. This yields 48,629 underlying free trees
of order17, partitioned by the actual number of degree-one vertices. The
provided exact shape files and checkers follow this generator; they are not
sampled random trees.

For a fixed underlying tree with leaf count ℓ, its heart H is obtained by
deleting all original leaves. It is a connected tree of order h=17−ℓ.
At each heart vertex, all attached original leaf positions are interchangeable.
Enumerate orientations of the h−1 actual internal edges, and on each attached
leaf group record only the number of edges directed into the heart. These
parameters exhaust all signed trees of that skeleton after permuting sibling
leaves. A fixed sign on the first internal edge removes global reversal,
which preserves the property of embedding into every tournament on a fixed
order. No assumption of free actions of other automorphisms is needed.
Exact residues are further deduplicated by the lexicographically least
rooted signed AHU key across all roots and global reversal.

## Heart gamma compression

For every oriented rooted heart, call an arc down if it points to the
parent, and let F_H(r) be the sum, over nontrivial connected down-arc
components, of their vertex count plus source count minus two. Apply the
same definition after reversal for U_H(r). These are the two Dross–Havet
root gamma values. If I original inward leaves are restored (at arbitrary
parents), F(r) for an old heart root is
    F_H(r) + 2I − #{parents receiving at least one inward leaf and
                         having no downward child before leaf restoration}.
Indeed each old leaf adds a down arc and a new source except the first
at a parent with no downward child. In that exceptional case it either
replaces the old active source, or starts a new trivial-edge component,
in both cases costing one rather than two. Outward original leaves do
not change F(r); reversal gives U(r).
For an original inward leaf x with parent u, rerooting from u to x only
removes the arc x→u from the down forest. The drop in the component
charge is 1+[full indegree(u)≥2] by the independently proved #249 local
accounting. Outward leaves cannot improve F because rerooting to them
adds rather than removes a downward arc, and similarly opposite signs
for U. Thus the exact minimum over all roots in both orientations is
computed using only heart-root bitsets and the locations of original
inward/outward leaf parents. The actual rootless capacity bound from
Dross–Havet Lemma 15 is 16+ℓ+min(F,U), since strict rerooting toward a
source attains the minimum of F. The independent control checks both
signed directions against explicit down-arc connected components.

## Actual median construction

When the gamma bound does not give 32, test a connected core from the
tree and each actual median-order window orientation using proper
rootless branch caps. An off-core component has exactly one attachment
arc into or out of a retained core vertex. All feasible seats of the
correct sign can be offered to any rootless embedding of that component,
because the designated component root is one of its internal vertices.
For an anchor with left or right offset d in the median window, adding
W side positions gives at least floor((W+d+1)/2) compatible positions
in the complete adjacent prefix/suffix by median feedback. Subtract
the known compatible positions *inside* the central window to get a
protected side pool. A lead job of mass b and capacity cap needs its
prefix consumed after placement plus surplus cap−b in this pool.
Ordering jobs by increasing prefix deadline makes this a deterministic
arithmetic check on both sides, valid for any host extending the exact
ordered finite window.

Directed paths are screened first, using only consecutive forward
median-order arcs and the worst count of in-window compatible seats.
The special side widths from this case are exactly
max over sorted jobs of 2*prefixMass+2*surplus+offset−1, or 0 if there
are no jobs. The adaptive step tests all legal orientations of each
central median window, intersects possible common left/right split
lengths across them, and independently rechecks exact raw edge maps
and every deadline for the resulting surviving split. The size identity
is L+h+R=32. The computations use b≤16 proper capacities (not B17), so
there is no circular order-17 branch assume-and-use.

## Verified strata and limits

The included actual-host32 certificate proves all order-17 oriented
trees with exactly ℓ = 8, 13, 14, or 15 original leaves. By separate
independent prior arguments, ℓ≤6 have the integral weighted few-leaf
bound floor(3(17+ℓ)/2)−3≤31, and ℓ7 is proved at 32 by the earlier
independent balanced-antidirected subtype calculation. At ℓ16 the tree
is a signed star: if both degrees d,r>0 with d+r=16, absence of a hub
with indegree in [d,31−r] would partition host32 into at most 2d−1
small-indegree and at most 2r−1 small-outdegree vertices by induced
averaging, impossible; a pure star follows from the maximum-score
bound ≥16. This does not cover ℓ9–12.

For the new actual leaf strata, coarse output columns are:
  leaves : underlying / grouped signed masks / gamma / direct / raw residue
  8 : 11848 / 186245376 / 185340041 / 797350 / 107985
  13: 249 / 172736 / 34205 / 130503 / 8028
  14: 49 / 11144 / 1719 / 9141 / 284
  15: 7 / 392 / 69 / 323 / 0
These masks need not be distinct under all underlying automorphisms.
For ℓ8 the 107,985 raw failing masks are partitioned by original skeleton
index modulo 16, preserving isomorphism orbits as the skeletons are distinct.
There are 97,934 normalized signed types, of which 97,816 close in
width≤6 (780,003 total successful model checks). Exactly 118 continue
to width7; 113 close there (151,759 checks), leaving five. All five
close on width8, with precisely 25,096 model checks each.
At ℓ13, 7,973 distinct types close at width≤6 (33,968 checks); at ℓ14,
247 distinct types all close at width4 (988 checks). At ℓ15 no adaptive
stage is needed.

For proper capacities see the noncircular branch-through-11 and B12–15
atlas map in the prior D17 order26 capsule. Uniform order16 capacity31
is from the independent actual order16/31 atlas (SHA
f0b5c2ce2d5498405e134eec1f1aa114489c44907ebf29951726dd3f5ab6dc82).
No order16/30 is assumed, and no order17 theorem is used for any subjob.
The previously published primary computational Sumner work through
order16 [Mat](https://aixiv.online/abs/2611.03526) does not contain an order17
conclusion. No priority or full conjecture resolution is asserted here.

