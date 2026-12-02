# Exact-five poles: bounded chords and multiply attached outsiders

Use the minimum-order unmatched disconnected exterior setting, with N
vertices globally and one pole H of order n, exact terminal path-length
set S of size five, and 3n<N. The latter holds for the smaller pole and
for the larger pole whenever n<2m+13, where m is the partner order.
All graphs are simple and no cycle has length in D={4,8,16,…}. The
inherited single forbidden offsets are 3,5,6,8, and each of offsets
0,1,2,4 must hit D. All terminal paths have length ≥3. The all-edge
three-copy ring is strictly smaller and forces (3S+3)∩D; 3S is the
three-fold Minkowski sum.

## No five-term arithmetic progression

Write S={a,a+d,…,a+4d}, d>0. An even d would violate having both a
+0 (even) and a +1 (odd) witness. If d=3, all lengths have one residue
modulo 3; 3S+3 would be divisible by 3, impossible.

If d=1 and 3≤a≤8, the five consecutive lengths include one of
3,5,8 (forbidden by +5,+3,+8, respectively). For a≥9, both +0/+4
witness powers lie in [a,a+8], an interval of ratio strictly below
2. Hence they coincide at a+4, the unique common element of
[a,a+4] and [a+4,a+8]. But a+1 then violates old forbidden +3.

If d≥5 is odd, the four required hits 0,1,2,4 must use distinct
powers because the shifts are distinct modulo d. Powers hit by
terms other than a lie in [a+d,a+4d+4], whose endpoint ratio
is strictly less than 4 for a≥3. That contains at most two
powers. The remaining two must occur in [a,a+4], possible only
at a=4, with powers 4 and 8, using shifts 0 and 4. The +1 hit
must then be 5+i d for i∈{1,3} by parity, and the +2 hit
6+j d for j∈{2,4}. Those two distinct powers in the high
interval would have ratio exactly 2. For (i,j)=(1,2),(1,4),
(3,2),(3,4) the equations give respectively no solution,
d=2, d=−7 or d=−2. (For (3,2) the +1 power is the larger.) This
exhausts all d.

## A longest terminal path

Fix a longest actual terminal path P=0,1,…,L, let r=n−(L+1)
be the number of outsiders, and set
Δ={L−s:s∈S, s≠L}, four distinct positive deficits. A **strict
shortcut ear** is a path with distinct endpoints on P, all
internal vertices outside P, and length strictly smaller than
the distance along P between its endpoints. Its interval is
the closed integer interval of its endpoint labels. When a
collection of such ears has pairwise disjoint intervals and
disjoint internal vertices, using any subset of the ears
produces an actual simple terminal path whose deficit is the
sum of the chosen positive individual deficits. Four ears
would generate at least five such subset sums; if any two
deficits differ, those two on their own give four distinct
sums, and each remaining ear gives another distinct maximum,
so at least six. Otherwise all deficits are equal and the
five lengths are exactly a five-term AP, already excluded.
Thus any fixed collection with pairwise distinct internal
ear vertices has no four pairwise disjoint intervals. The
standard greedy interval stabbing rule (choose the smallest
right endpoint of remaining intervals, remove all hit) uses
at most three points: the intervals providing successive
chosen right endpoints are themselves pairwise disjoint.

Every chord of P is a strict ear of length 1. A span d
must have d−1∈Δ, hence at most four span classes. Fix one
span d and one stabbing point. Two chords of this class
start at i<j, with 1≤e=j−i≤d. For e=1 they make a C4
with the two corresponding path edges (d≥2, so those arcs
are disjoint). In the remaining cases follow the first
chord, walk backwards from i+d to j, take the second chord,
then continue forwards. This is simple, including when
e=d and the backwards segment is empty. Its deficit is
2e−2, a positive even member of Δ. Fixing the earliest
start proves the group has at most 1+|Δ_even| members.
As S contains both parities, |Δ_even|≤3. If L is odd,
then the +0 and +2 hits require two distinct even lengths
(their equality would give two dyadics 2 apart), so at
most two positive deficits are even. Thus there are at
most 48 chords (36 with odd L).

Each outsider has at most five path neighbors. Fix its
earliest neighbor i. For every other one j, spacing one
would lengthen P using a two-edge ear, spacing two would
create C4, and any greater spacing gives the distinct
positive deficit j−i−2∈Δ. Hence at most four other
neighbors fit. Choose one two-edge ear for every outsider
with at least two path neighbors. These chosen ears have
pairwise distinct internal vertices. They can be stabbed
at at most three points, even jointly with all chords.
Each two-edge ear span d satisfies d−2∈Δ, so at most four
span classes. In a single span-and-stab group, compare
starts of ears using distinct outsiders. Equal starts
give C4; e=1 gives a simple longer portal path by the
same crossing/backtracking route; e=2 gives C8 from
the two ears and the two disjoint path arcs of length
two (e<d since d≥3). For e≥3 the crossing/backtracking
route, including a possible e=d touch, yields the positive
even deficit 2e−4. Again each group has at most four
members (three when L is odd). At most 48 outsiders
have at least two neighbors on P (36 when L is odd).

All L+1 path vertices, including the exact-degree-two
terminals, require at least one incidence outside the
backbone edges. Count two per chord and one per edge
to an outsider. The number of the latter is at most
min(5r,r+192) (or min(5r,r+144) for odd L). Therefore

    n ≤ min(96+6r, 288+2r),
    n ≤ min(72+6r, 216+2r) if L is odd.

In particular any such Hamilton-terminal-order cap is
96 (72 if L odd), and in any unbounded family a longest
terminal path has at most n/2+144 vertices (n/2+108
in the odd subcase). This is a route-shape obstruction,
not a proof that exactly five lengths are impossible.
It does not assume biconnectivity, though that is the
interesting unresolved branch after the previous theorem.
