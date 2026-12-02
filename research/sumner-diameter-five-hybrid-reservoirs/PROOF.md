# Hybrid disjoint reservoirs for diameter-five crossed trees

Fix the center arc c→d of a fully crossed tree with bare centers and both arm
signs. Source arms point into their designated centers and out to their leaves;
sink arms reverse both directions. The four role lists in order are source at c,
sink at c, source at d, sink at d. Their masses m_i count both roots and leaves.
Their local capacities q_i are the decreasing star queues:
Q(f)=max_j(2 f_j + sum_{i<j}(f_i+1)), or 0 for the empty list.
P_Y and P_X are the respective aggregate source and sink queues.

Let A,B count source/sink arms, X,Y be the sink/source leaf totals, F=X+Y,
a=A+B, n=F+a+2, M=2n−2, T=M−2. Define

    U = P_Y,  W = P_X
    R0 = T−U−W
    Rcross = T−max(q0+q3,q1+q2)
    s = min(F+A−U,F+B−W).

**Theorem.** If there is an integer 2≤k≤min(2s,M) such that, writing
H_j=floor(j²/4) and C_k=binom(k,2),

    (M−k)H_k+k H_(k−1)+H_k(R0−1) < C_k(2Rcross+1),     (H)

every host tournament of order M contains the original oriented tree. There
is no bound on counts or sizes of bundles and no restriction on role footprints.

## 1. Actual four-pool allocation at one arc

A uniform-sign f-leaf star fits in any 2f eligible seats by degree averaging.
Processing the local decreasing queues thus fits their full reservations.
The aggregate same-sign queue works even when different jobs use different
centers: from each job's actual eligible neighborhood, previous jobs can delete
at most their combined mass. The aggregate queue always meets both individual
local queue requirements: a local job's doubled demand plus earlier local
masses is at most the corresponding full sorted-queue term. Moreover ordering
larger bundles first minimizes the required queue among all orders, by swapping
adjacent f≥g: max(2f,f+1+2g)≤max(2g,g+1+2f). In particular there is no reason
to replace the aggregate threshold by a local block order.

Call a host vertex good if its indegree is at least U+1 and outdegree at least
W+1. For the edge c→d of two good vertices define four categories among the
other T vertices: E=common predecessor, F0=common successor,
L={c→z→d}, R={d→z→c}. Each seat is eligible for exactly two roles, one per
center. Every role sees at least q_i eligible seats, even after excluding
the other center.

Try to reserve four disjoint q_i-seat pools using capacitated Hall. It suffices
to check subsets of role types: taking fewer copies of a given positive-demand
role leaves the same eligible union and decreases the demand. Same-center
pairs and all sets of three roles see the entire T seats. Total local demand
is at most 2F≤T because each f+1≤2f. Thus failure can only be a pair of roles
at different centers, whose eligible union is the complement of one category.

If max(|L|,|R|)≤Rcross, neither opposite-sign pair at different centers can
fail: its excluded category is mixed, its demand at most T−Rcross. Therefore
any failing pair has the same sign. Its excluded category has size strictly
larger than T minus its combined demand, hence enough for the two complementary
queues. Fill the failing pair entirely using its eligible neighborhoods:
use the sorted same-sign aggregate order, which interleaves the two local
lists whenever their sizes demand it. It uses no seats
from the excluded category. Fill the complementary pair in disjoint q_i-seat
reservations inside that untouched category. If Hall succeeds, fill the
original four disjoint reservations instead. All arc incidences use the actual
original designated centers, and every leaf and arm root has a distinct image.

## 2. Finding the actual arc

Good outdegrees lie in the interval [W+1,T−U], of width R0−1. Take k good
vertices. On a pair with actual edge c→d, |L|−|R|=outdeg(c)−outdeg(d)−1.
Summing |L|+|R| counts outgoing adjacency-bit distinctions across the pairs.
A vertex outside the k contributes at most H_k distinctions; one inside
contributes at most H_(k−1), since pairs containing it do not count. Sorting
scores and charging each successive gap to pairs crossing its cut bounds
the total absolute score gap by H_k(R0−1). The fixed center-arc offsets
cost at most one extra per pair. Twice the sum of the mixed maxima is
therefore at most the left side of (H) plus C_k. If all mixed maxima were
at least Rcross+1, their doubled total would be at least 2 C_k(Rcross+1),
contradicting (H). So one genuine usable edge exists.

The improvement is that the outdegree score range is controlled by
same-sign capacity, whereas the admissible mixed maximum depends on the
two *local* opposing demand sums, so Rcross can be much larger than R0.

## 3. If there are fewer than k good vertices

Let g be their actual number. The bad classes H={indegree≤U} and L={outdegree≤W}
are disjoint because U+W≤P_Y+P_X≤2F<M−1. Their sizes h,l satisfy
h≤2U+1 and l≤2W+1 by degree averaging inside each class. Using h+l=M−g
and the definition of s gives h≥2A+1+2s−g and l≥2B+1+2s−g. Since
g≤k−1≤2s−1, h≥2A+2 and l≥2B+2. Either h≥W+A or l≥U+B: if not,
h+l≤U+W+a−2≤M−2s−4, contrary to h+l≥M−2s+1.

If h≥W+A, embed the core consisting of both centers and all B sink roots
in L, using the verified diameter-four theorem (this skeleton has diameter
at most three and order B+2). Every selected center has at least h−W≥A
predecessors in H. Place the source roots greedily at their own centers'
predecessors, avoiding previously placed source images. If l≥U+B reverse
the construction. Every selected source root has outdegree≥M−1−U≥n−1;
every selected sink root has indegree≥M−1−W≥n−1, by the definitions of
s,U,W. After excluding the other a+1 core images, every root still has at
least F appropriate seats. Greedy leaf placement finishes the actual
original-label embedding.

## 4. Explicit unbounded-arm family beyond the previous tests

For each integer j≥1, take the role lists

    ([], [30j,18j,14j,1 repeated j times], [8j+1], [28j,10j]).

Its diameter is five, and its arm count is j+6. Its exact local values are

    q = (0,76j+2,16j+2,56j),   m = (0,64j+3,8j+2,38j+2).

The second queue peaks at the 14j item; its unit tail costs at most 64j+3.
The aggregate sink queue equals 110j+4, peaking at its 10j item; its unit
tail costs at most 102j+5. Consequently

    A=1, B=j+5, F=109j+1, T=220j+14, U=16j+2, W=110j+4,
    s=2, R0=94j+8, Rcross=128j+10.

For k=4 the margin in (H) is 280j+42>0.

The old binless aggregate test only has k≤4 at this s and fails k=2
directly; for k=3 and k=4 its left side exceeds the right by exactly
64j−8 and 128j−18. The sharpened three-vertex test fails R0≥T/2−1.
Even the enlarged four-local-queue cap for sinks, 110j+7, is smaller than
both across-center sequential sink thresholds 114j+4 and 120j+3. The
older opposite-arm two-partition test also fails its capacity hypothesis,
since the sink-at-c/source-at-d pair costs at least q1>min(P_X,P_Y).
The dominant opposite pair has remainder 71j>15j−3. Even the largest
bundle fails the dominant trimming trigger 3(30j)≥F+a−1, and the sink
queue exceeds 2(30j)+1, excluding the near-first induction. These are
comparisons against the explicit earlier tests, not every prior proof.

The theorem is analytic and uses the verified diameter-four theorem only on
the core in Section 3. It is not a general diameter-five proof, not Lean
verified, and no priority is asserted. Same-sign queue overlap alone is no
longer an obstruction under this test.
