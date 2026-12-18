# Deficit 17: one incoming branch of order 16

Let n≥30, d=n−17, and let p be the marked tree vertex with d incoming
components and one outgoing leaf. Assume there is one incoming branch
B of order 16. The other d−1 incoming components are singleton leaves
and there are no more outgoing branches: the entire fifteen-unit
excess is already spent on B. This tree embeds in every tournament
of order 2n−3.

If a host vertex has at least 31 predecessors and a successor, first
check that it has at least d+15 predecessors. For n≤32 this is automatic.
For n≥33, use a maximum indegree vertex (after removing a possible
global sink as below), so the predecessor count is at least n−2=d+15≥31.
Place B in its predecessor set using the exact host-31 atlas; the
position of its root is immaterial because every vertex of that set
points to the hub. There remain at least d−1 predecessors for its leaves
and an unused successor for the outgoing leaf.

In detail, remove the global sink if there is one (it will serve as
the outgoing leaf), and call the working tournament H of order Q.
A maximum indegree m satisfies m≥ceil((Q−1)/2)=n−2=d+15, whether
Q=2n−3 or Q=2n−4. Choose a maximizing p. If m≥31 the preceding
argument applies. Otherwise n=30,31,32 and m≤30. The ordinary
[Dross–Havet leaf bound](https://arxiv.org/abs/1812.05167) is at most 28
for B with at most four leaves, enough since m≥28.

For the remaining B, define lows in H by indegree at most 14. The sum
of all deficits from the maximum indegree is
`D=Q*m−Q*(Q−1)/2`, so there are at most `floor(D/(m−14))` lows.
Delete k distinct nonroot leaves from B, where k is read from the
`check_high.py` table. In every case k≤4, enough since B has at least
five leaves. The non-low predecessor set of p has the necessary
U_(16−k)=2(16−k)−2 seats by that table and the [previously verified](https://github.com/derekblair/math-proofs/blob/5f9a8d9f7def6d9060d034fa4cdc827dd66f0f03/research/sumner-deficit16-order28/README.md)
universal capacities through 15. Embed the trimmed tree there.

All deleted leaves still have a parent in the embedded copy.
The image of such a parent has at least 15 predecessors. Among these
at most 15−k are occupied by other branch vertices in the reduced
copy, and p is not a predecessor. It has at least Q−1−m≥25 successors;
at most 16−k of those are occupied including p. In either sign there
are at least k initially available neighbors distinct from p, so all
k leaves can be placed greedily. The original predecessor set of p
has at least d+15 places, of which at most 16 were used by B. Use
any d−1 remaining predecessors for the extra p-leaves. Either use the
removed sink or an unused successor: the reduced B occupied only
predecessors and reinserting the k leaves used at most k successors.

At stable n≥33, this shape comprises 3,466,799,104 distinct strict
unrooted reversal classes. The rooted branch count comes from the
signed multiset recurrence checked in `check_high.py`. A non-p
vertex has ordinary degree at most 16, whereas an eligible vertex
requires degree at least d+1≥17. The reverse marking at p also fails
because p has exactly one outgoing arc. Thus normalizing direction
and counting the single signed rooted B introduces no marking or
sign repeats in this row. It is **not** an increment of that entire
size over any earlier deficit-17 lower bound; other methods may
already certify many rows in the same shape. No other deficit-17
shape is claimed here.
