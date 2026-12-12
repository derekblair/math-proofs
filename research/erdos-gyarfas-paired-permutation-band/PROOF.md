# Long paired permutation bands force dyadic cycles

Let r>=2 be a fixed long lag, and let there be T consecutive high
layers each of size s>=1. Between sites at levels i and i+1 and
also at i and i+r (when those levels exist), specify arbitrary
bijections, regarded as directed forward edges of an auxiliary M.
Replace each auxiliary edge by a two-edge path through its own
distinct cubic midpoint in the actual graph G. At every site with
both outgoing edges, assume that its two outgoing midpoints are
also joined by a G edge (the outgoing paired triangle). No
restriction on extra ambient edges is necessary. In this scope:

  T >= 15 * 4^(s-1) + 2r + 1  implies a simple dyadic cycle in G.

This covers arbitrary per-layer lag maps of a finite layered
permutation band; it does not require periods, group actions,
or an abstract regular deck. Reversing the order gives the
corresponding all-incoming theorem. It does not cover arbitrary
mixed pairings or unrestricted asynchronous strips.

## Gauge and actual two-rail lift

Index all sites in layer zero by one label set X. Propagate these
labels by the consecutive lag-one bijections. In the resulting
charts every lag-one edge preserves its label. The lag-r bijections
then induce arbitrary permutations P_i of X; this is relabeling,
not an additional condition on the matchings.

If P_i(x)=P_(i+1)(x)=x for any x, the four levels
i,i+1,i+1+r,i+r on rail x give a simple auxiliary C4 (r>=2),
hence an actual C8 by subdivision.

Otherwise fix any rail label x. Suppose for two source indices
i<j that P_i(x)=P_j(x)=y different from x. Go forward on rail x
from i to j, across the lag-r chord at j to rail y at j+r,
backwards on rail y to i+r, and across the reverse chord at i.
This is a simple M cycle: each rail segment is internally
injective in its level coordinate, and x and y are different
even if their ranges of levels overlap. Its length is 2d+2
where d=j-i>=1. All midpoints in its ordinary subdivision are
distinct and disjoint from the highs.

At x_i the two used outgoing edges form a designated pair;
shortcutting through their midpoint edge loses one edge and
removes that high. At y_(j+r) there are two used incoming edges,
so it needs no adjustment. At each of the other 2d sites
there is one used outgoing and one used incoming edge. Pair
the used outgoing midpoint with its other outgoing midpoint
at that same site; this other midpoint is omitted from the
subdivided cycle. Keeping the high and going via the omitted
mate adds one edge. This applies also if the bulk model
supplies an extra outside mate instead of a missing boundary
arc, provided it really is a distinct omitted cubic arc.
In the stated bare strip, j+2r<=T ensures even the last
mixed site y_(j+r-1) has both outgoing edges available.

These detours are independent. A midpoint used as a detour
is not one of the cycle midpoints (the used outgoing edge
was unique at that mixed site) and cannot be a detour from a
different center (each edge has one outgoing source). All
added vertices are therefore distinct, and the optional
shortcut removes a distinct high without interfering with
any other local choice. This gives literal simple cycles of
every integral length in [4d+3, 6d+4], including d=1.

## Finite pigeonhole bound (no periodicity)

If no consecutive maps fix x, then in each adjacent source
pair one of the maps sends x to a different label. Take the
s adjacent-source blocks at b_j=15*4^j, meaning the pairs
{b_j,b_j+1}, for j=0,...,s-1. In each block select one index
whose image of x is not x. (For s=1 there is necessarily
the fixed-map square branch.) There are only s-1 possible
images, so two of these give the equal-image simple rails
described above. If their block indices are a<j, their
source distance d obeys

  (45/4)*4^j - 1 <= d <= 15*4^j + 1.

For the explicit dyadic Q=64*4^j, we have
  4d+3 <= 60*4^j+7 <= Q,
  6d+4 >= (135/2)*4^j-2 >= Q
since j>=1. Both sources are at most 15*4^(s-1)+1,
so T in the theorem ensures all necessary mates. Taking
the corresponding independent adjustments gives an actual
simple C_Q.

Two auxiliary observations:
- A four-term arithmetic progression of sources with a common
  nonfixed image and step d already suffices. Separations 2d
  and 3d yield densely overlapping integer intervals
  [8d+3,12d+4] and [12d+3,18d+4]. The maximum divided by the
  minimum is at least two because 18d+4 - 2(8d+3)=2d-2>=0,
  including d=1. A dyadic lies in their union.
- If a nonfixed image at some source repeats every p levels,
  take a dyadic Q>=12p+1 and k=ceil((Q-4)/(6p)). Then
  6kp+4>=Q and 4kp+3 <= (2/3)Q+4p+1/3 <= Q.
  This forces a dyadic after source separation kp, for odd or
  even periods. In particular the earlier periodic high/cubic
  no-even-support family only avoids bounded cutoffs, not
  dyadic cycles on arbitrarily long bands for its fixed deck.

## Scope of uniform orientation and replay

One structural way to obtain the uniform requirement is this.
At each site of a connected fully paired degree-four interior,
suppose its unique pair is pure (either the two incoming midpoints
or the two outgoing midpoints); assume every internal edge is
marked at exactly one of its ends. For an edge directed u->v,
it is marked at u iff u uses outgoing and at v iff v uses
incoming. Exactly one forces the same pure mode at u and v.
Hence the mode is uniform in that connected region. Without the
exactly-one condition or with mixed pairs this argument does not
apply. The theorem only uses the stated regions where the relevant
centers' pairs are actually present.

Run python3 verify.py. It builds actual adjacency graphs from
independently permuted charts and gauges them through the
literal lag-one maps, checks the equal-image cycles for lags
2,3,5 and separations 1 through 12, checks ALL combinations of
shortcuts and detours for distances <=4, and checks a literal
representative for each length at larger distances. It tests the
fixed-map square, actual dyadic lifts in arbitrary-permutation
bands, and the period/progression arithmetic including separation
one. It uses no graph generation package. No Lean, priority,
or unrestricted Erdős–Gyárfás claim.

An independent JavaScript check literally constructs and verifies 24,898
distinct cycle length/choice controls (with duplicate lengths from different
choices), and 19 additional fixed-image squares, across 54 raw permutation
charts. The test traverses each claimed physical cycle edge and checks
simplicity. Ordinary Lean `Window.lean` verifies the explicit geometric
window, its equality to a power of two, and the optional progression
window. It does not verify all graph geometry or the entire theorem.
