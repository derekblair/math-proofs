# Balanced passing points for the configuration-width question

This is an interface lemma and a check on a proposed lower-bound construction
for [Cao–Qi–Wang, Question 11.2](https://arxiv.org/html/2611.34013v1#S11).
It does not bound the number of interface levels in their width induction.

## Dimension-free witness radius

Fix a configuration and a target chain l. Write
(g_j(x)=\pi_l(x)-\pi_j(x)), including (g_l=0). Use pair spread
(\|x-y\|=\max_j(g_j(x)-g_j(y))-\min_j(g_j(x)-g_j(y))).
It is independent of l. Interpolate consecutive vertices of the target
chain by line segments. For a source position v enclosed by the target
chain, at its two bounds the vector e(x)=g(x)−g(v) is respectively
coordinatewise nonpositive and nonnegative. Along the interpolated chain,
every e-coordinate is nondecreasing. The continuous monotone function
(\max e+\min e) therefore vanishes somewhere between the bounds.

Choose any such balanced point p, and put (d(v)=\max e(p)=-\min e(p)).
This is the minimum of (\|g(x)-g(v)\|_\infty) over the whole target
curve: before p the minimum component is at most −d, and after p the
maximum is at least d. Thus d is 1-Lipschitz in the pair-spread metric,
as the distance to a fixed set in a norm that is at most pair spread.
Also (\|p-v\|=2d(v)).

If d(v)>0 and (\|u-v\|<d(v)), the two opposite strict signs persist
at p for u. Suppose u is also enclosed. The two consecutive target
vertices opposite the ends of a segment containing p are inside u's
demand interval: the right endpoint has one coordinate greater than u
and cannot be at or before the lower bound; the left endpoint has one
coordinate less than u and cannot be at or after the upper bound.
They therefore meet the demand. If p is an exact target vertex, it is
interior between the bounds for v, and either incident segment works by
the same strict-sign test. If d=0, use a segment or tied vertex at the
touching position, breaking equal-position ties by the reference
potential as in the original construction.

The key is the radius d for one witness pair, i.e. half the pair-spread
distance to its balanced passing point, with no k loss in robustness.
The minimizing point need not be unique, and this proof does not claim
a Lipschitz selection of p.

## Small spheres give O(k³) formal one-way interfaces

For each ordered pair of distinct source and target chains, cluster the
missed source vertices. On the source chain use scalar progress equal to
the sum of its own coordinates. Pair spread between two positions along
this chain is at most the progress difference, while progress difference
is at most (k−1) times pair spread. Associate to each missed source
vertex v a closed progress interval of radius d(v)/8. Scan in descending
d, retaining a representative interval if disjoint from all retained
intervals. Each discarded source v is assigned to a retained w whose
interval overlaps it. Then the progress distance to w is at most d(w)/4,
so their pair-spread distance is at most d(w)/4 and
(3d(w)/4\le d(v)\le d(w)). Assign w's balanced witness pair to every
member. The distance from any member to w's passing point is at most
(9d(w)/4).

For clusters with some member in a diameter-D region, choose one such
member per cluster. Restrict first to d(w)≤T: the selected member
progresses span at most (k−1)D, each interval center is displaced by at
most T/4, and each radius is at most T/8. Disjointness gives
(\sum d(w)\le4(k-1)D+3T). For d(w)>4D, if such clusters exist, their
largest and smallest radii obey (d_{max}\le(4/3)(d_{min}+D)\le(5/3)d_{min}),
using the Lipschitz bound on the chosen members. The same span argument
bounds their number by (4(k-1)D/d_{min}+3d_{max}/d_{min}=O(k)).

Consider concentric centered-coordinate cubes of radius r∈(R,2R), where
each coordinate is a potential minus its cross-label mean. The outer cube
has pair-spread diameter at most 8R. An outside witness for a member
inside a cube is either an endpoint of a native segment meeting the
boundary, or belongs to a cluster with member inside but passing point
outside. In the latter case the interval of radii in which that cluster
can be charged has length at most `min(R,9d(w)/4)`: the maximum absolute
coordinate is 1-Lipschitz in pair spread. For each ordered pair of
chains take T=4D in the span estimate. Small clusters contribute
O(kR) to the integral and large clusters O(kR) via their count. All
ordered pairs together give O(k³R). Native segments contribute O(kR)
by the dimension-free clipped extremum-variation argument in
[the centered-shell note](../../centered-shell/CENTERED-SHELL.md), which applies to any
interval of width R inside the outer cube. In detail, between first
and last outer-cube contact the owner's centered coordinate advances
by at most 4R, so each of the upper and lower envelopes has total
variation at most 12R. Counting witnesses by two endpoints per charged
segment or cluster gives a noncritical radius with O(k³) interface.
This is a local one-way bound; it does not control stacked pins.

## Why the previous grid does not give a formal-width lower bound

The physical and seam-event grid in [the cyclic support construction](../CYCLIC-SUPPORT-GRID.md)
matches a single difference at the two vertices of each seam event.
A genuine tie in Definition 5.4 matches **all** potentials. For these
four track orders, no assignment matching all potentials on every seam
event can retain the strict seam level order once the number n of levels
satisfies n≥s+2, where s is the offset in the track order.

Identify the paired sites provisionally, and denote the four seam rails
by A,B,C,D. Let `(i,j,a,b)` stand for the nonnegative increment of
`π_i−π_j` from a to b on chain i. For t=0 the following increments sum
identically to zero (all levels may be translated by t):

```
(0,1,D_s,A_0)       (0,2,A_0,D_(s+1))   (0,3,D_(s+1),A_1)
(1,0,B_(s+1),A_(s+1))  (1,3,A_1,B_0)   (1,2,B_0,A_0)
(2,3,B_0,C_0)       (2,0,C_s,B_(s+1))   (2,1,B_(s+1),C_(s+1))
(3,2,D_(s+1),C_(s+1)) (3,1,C_(s+1),D_s) (3,0,D_s,C_s)
(0,1,A_1,A_(s+1))   (2,3,C_0,C_s)
```

Each endpoint order follows the original native direction (not the
alternating seam orientation). The last two rows are strictly positive
under the original strict level assumption. Coordinatewise cancellation
therefore proves incompatibility. It does not constrain arbitrary
formal-width lower-bound constructions and, in particular, does not
address gap demands with no ties.

Run `python balanced_witness_check.py` for 500 exact-rational checks of
the balanced point and 1,170 exact translated checks of the cancellation
and its endpoint orders. The general proofs are above; there is no
end-to-end Lean or novelty claim. Next: exploit the stronger robustness
to compress *inherited* witness pins, not merely the cost of one cut.
