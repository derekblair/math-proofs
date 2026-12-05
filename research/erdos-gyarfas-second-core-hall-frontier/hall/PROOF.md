# Weighted face-compatibility cuts

Every finite connected simple cubic graph with a polyhedral
cellular embedding in the projective plane and at most six
bare second-core vertices has a cycle of length 4, 8, 16 or 32.
The same is true when the surface has Euler characteristic
zero (torus or Klein bottle) and there are at most four bare
second-core vertices. The original order is unrestricted.
Bare vertices and the contracting modules are defined in
[the two-contraction proof](CONTRACTION.md).

Assume those four target cycles are absent. The previous
results cover [projective b≤5](BARE5.md) and [χ=0,b≤3](FUSED.md).
Let N be the even order of the second core and χ its Euler
characteristic. The [bare-star theorem](STARS.md) gives
\(33N\le282b-390\chi\), and the simple dual of order
\(F=N/2+\chi\) has \(3N/2\) edges. Thus N is one of
10,12,…,38 for (χ,b)=(1,6), or 14,16,…,34 for (0,4).

## Face pair compatibility

Use the [face-and-star integer relaxation](FUSED.md),
including the exact cycle intervals and global long count.
Let \(x_f\) be its nonnegative integer facial counts by
state \(f=(d,u,m,s,k)\), for lengths, U/M/S counts and
long S count. Clean short states are those with u=0 and
d≤8; their faces are [collectively vertex-disjoint](PREVIOUS.md).
There are at most nine such states.

Suppose a clean short face of state f is adjacent to an
outside face of state g. The shared edge endpoints are
M or S, and if there are q S endpoints then there are
2−q M endpoints. Both face palettes must have the counts
to supply these endpoints. On the q S endpoints let
a and c count the long flags of f and g respectively.
Each endpoint is long on at most one side; hence
a+c≤q. The respective face long totals must be attainable
from these flags and their other S corners.

Their union has a simple boundary of length \(d_f+d_g-2\);
its U count is the sum of the two counts, its M count is the
sum minus \(2-q\), and its S count is the sum minus q.
Each shared S endpoint is long on the union if neither
previous incident corner is long. The total number of
long corners on the union is therefore
\(k_f+k_g+q-2(a+c)\). Every feasible choice here can be
tested by the lifted length interval. Call f,g compatible
if at least one choice passes. This is only a necessary
condition for adjacency, so any unrealized choices are
harmless for the proof.

## Subset capacity cuts and certificate

Fix any nonempty subset A of the clean short state set.
Its faces have degree sum \(\sum_{f\in A}d_f x_f\), which
counts distinct edges to outside faces. Such a contact
can go only to an outside state g compatible with some
f∈A. The selected contact edges along any one outside
face are vertex-disjoint (all clean short faces are), and
all their endpoints are nonbare. Thus the following exact
inequality is necessary:
\[
 \sum_{f\in A}d_f x_f
 \ \le\
 \sum_{\substack{g\text{ outside}\\g\text{ compatible with some }f\in A}}
           \lfloor(d_g-u_g)/2\rfloor\,x_g .
\]
The code adds these rows for all subsets A (at most 511).
It keeps every feasible global count, because every
actual map satisfies every row. No assumption about
realizing face histograms, or about per-face greedy
matching, is made.

All 26 integer systems are ruled out by 27 exact Farkas
leaves using the same arithmetic verification described
in FUSED.md. Only the projective N=18 case needs one
binary integer split; the other cases have one leaf each.
The replay regenerates the local stars and every pair test
and does not call a numerical solver or use a surface
census.

Replay with python3 verify.py. The finite reasoning is
exact, but the topology is written rather than formalized
in Lean. The unrestricted conjecture remains open.
