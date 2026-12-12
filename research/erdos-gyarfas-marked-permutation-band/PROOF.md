# Arbitrary exactly-once markings in paired permutation bands

Use T equal-size high layers (size s), bijective lag-one and
fixed lag-r matchings for r>=2, and an ordinary cubic midpoint
subdivision for all these edges. A mark at one end of an
auxiliary edge means its midpoint is paired by an actual
midpoint-to-midpoint edge with a second outgoing, incoming,
or other distinct midpoint at that high site. Each midpoint
has at most one mate (automatic for a cubic midpoint).
Assume each relevant auxiliary edge has exactly one marked
end; its mate can be the midpoint of an omitted auxiliary edge
or another cubic spoke at the same center. There is no pure mode assumption.
Under this hypothesis, every sufficiently long such band
has a simple dyadic cycle in the actual graph.

### Longitudinal charts and turning lengths

Gauge lag-one matchings by propagating labels from layer zero,
so a lag-one edge follows the same rail and the lag-r edge
acts as a permutation P_i in those labels. Two consecutive
indices fixing the same label x give an auxiliary C4:
levels i,i+1,i+1+r,i+r on rail x. Its subdivision is C8.

When P_i(x)=P_j(x)=y is a common nonfixed image at i<j,
the auxiliary two-rail cycle C(j) follows x from i to j,
the chord to y at j+r, y backwards to i+r and the reverse
first chord back to x. Its length is t=2(j-i)+2, and it
is simple.

On a simple auxiliary cycle of length t, a paired turn uses
the two midpoints of their common designated pair at one high,
and can shortcut by one edge. If the paired-turn count is k,
it accounts for 2k marked ends, two per paired turn.
The other t-2k marked ends can each detour by one edge:
take the actual mate of that edge midpoint at its marked high.
The mate is omitted because otherwise both adjacent cycle
edges at that high would be the pair. Distinct detours use distinct mates after the immediate
C4 case is ruled out. Indeed, if two different used midpoints
A and B had the same unused cubic mate Z at the same high H,
then H–A–Z–B–H is already a simple C4. If their centers are
different highs H and H′, then Z would have the four distinct
neighbors H,H′,A,B, contrary to being cubic. Paired-turn
shortcuts use only existing cycle midpoints, and removed highs
are disjoint from all inserted cubic mates.
Two different mixed pairs can even supply a detour on each
side of one high. Thus the entire integer interval
[2t-k,3t-2k] is realized by simple actual cycles, including
if extra paired edges lie outside the outlined band.

Fixing i, x, y, let k(j) count paired turns when the far
equal-image chord is j. If j increases and still has image
y, all strict interior turns remain, and all fixed-end
turns remain. Only the old far endpoint turns at x_j and
y_(j+r) can be lost. Therefore k(j')>=k(j)-2 for j'>j.
This is a one-sided persistence bound, not a claim that
the marking is uniform or periodic.

### Eighteen equal-image sources suffice

Suppose i,i+h,...,i+17h form an arithmetic progression of
chord sources with the same nonfixed image y of x, h>=1.
Let Q be the least dyadic >=32h+4. Then
  32h+4 <= Q <= 64h+8 <= 68h+4,
including h=1. The ordinary subdivided lengths 4mh+4,
m=8,...,17, cover an ordered bracket of Q. If Q is equal
to one of them the ordinary subdivision gives the cycle.
Otherwise choose d=mh (8<=m<17) with
  A=4d+4 < Q < 4(d+h)+4=A+4h.
The short cycle C(i+d) has upper endpoint 6d+6-2k_-.
If it reaches Q we are done; otherwise
  k_->d+1-2h.
On the longer span the paired count k_+>=k_--2, so
  k_+>d-1-2h>=6h-1>=4h.
Its lower endpoint 4(d+h)+4-k_+ is therefore less than Q,
and its upper endpoint is at least its ordinary subdivision
length A+4h>Q. It gives a simple actual C_Q. This uses both
interval sides and does not ignore possible fully paired
shorter rails.

### Existence of a monochromatic progression

If s=1 the fixed-map square handles any band with at least
r+2 layers. For s>=2, choose one rail x. Unless a square
already occurred, each adjacent pair of valid chord indices
(2a,2a+1) contains an index where P_i(x) is not x. Select such
an index and color block a by its offset 0/1 and its nonfixed
image y. This needs at most 2(s-1) colors. By the classical
finite van der Waerden theorem, W(2(s-1),18) blocks suffice
for a monochromatic 18-term progression of blocks. Their
selected sources form an actual arithmetic progression
of step twice the block step with the required common image.
For example T>=2W(2(s-1),18)+r suffices under the genuine
mark-per-edge assumption on the traversed band. This is a
large existence bound, not asserted sharp. No identity or
periodicity of the lag-r permutations is needed.

### Boundary cleanup when every clean site has one genuine pair

Let S be a consecutive interval of m layers consisting of
degree-four auxiliary sites. The local auxiliary edges here are
exactly the two lag matchings in each direction. Count marks on
these auxiliary incidences; write m_v for the number at a site
v, with at most one mark per internal auxiliary edge. Let delta
be the number of auxiliary edges crossing S, and c the count of
marks on their inside endpoints. The number u of unmarked
internal edges is exactly
  u = sum_(v in S)(2-m_v) + c - delta/2.
Indeed there are 2|S|-delta/2 internal edges by the degree-four
identity, and sum m_v - c marked internal edges. Thus
u <= sum(2-m_v) + delta/2.

In particular if each site has exactly one designated pair of
auxiliary midpoint incidences, then m_v=2. Across the two
endpoint cuts at most 2s(1+r) edges cross, so u<=b=s(1+r).
Delete one endpoint layer for each unmarked internal edge.
At most b layers are deleted; the remaining contiguous intervals
have no unmarked internal edge. One of these intervals has length
at least floor((m-b)/(b+1)). Within it, the chart has genuine
exactly-once marking on every traversed edge. Its mate is allowed
outside the interval, as it was for the earlier actual lift.
For example m >= (b+1)L+b guarantees a run of length at least L,
where L=2W(2(s-1),18)+r for s>=2. This enlarges the structural
conclusion from an exactly-once strip to a long interval of sites
each with one genuine pair, but says nothing about unrestricted
absence of such pairs.

### Exact replay and scope

Run python3 verify.py. It builds 180 actual subdivision
graphs from independently chart-permuted cyclic test bands,
assigns mixed marks by literal randomized Euler circuit
orientation (each center owns two edges, each midpoint
owned exactly once), and verifies every generated cycle by
actual adjacency, closure and pairwise vertex distinctness.
It checks monotonic persistence, endpoint adjustments and
the exact dyadic literal on the eighteen-source progression,
and independently checks the bracket arithmetic for
h=1,...,10000.

This is a written theorem and source replay, not Lean.
It does not cover arbitrary unmarked edges, arbitrary
asynchronous orders, or the Erdős–Gyárfás conjecture in
general. The exactly-once marking condition in the actual
paired graph matters; no such coverage is inferred from
the private-incidence statistic alone.

An ordinary Lean companion `MarkedWindow.lean` verifies the
interval overlap inference and the unmarked-edge accounting
under two marks per site. These are arithmetic endpoints, not
end-to-end formalizations of the geometry or the Ramsey step.
