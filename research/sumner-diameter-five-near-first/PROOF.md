# Near-first queue closure and literal good-edge obstructions

Fix an arbitrary bare, fully crossed diameter-five directed tree with center edge c→d. A source arm points to its designated center and to all its leaves; a sink arm receives from its designated center and all its leaves. Both arm signs occur. There is no restriction on which original arm labels belong to either center. Write q for the number of arms, X and Y for the total sink/source leaf counts, V=X+Y, n=V+q+2, N=n−1, M=2N, T=M−2, and x,y for the largest sink/source bundles. Let P_X,P_Y be the sorted queues, (P(f)=max_j(2f_j+sum_{i<j}(f_i+1))). This packet concerns the actual sharp host order M.

## 1. A conditional arbitrary-order closure, hence a necessary condition on the smallest counterexample

**Theorem.** Suppose deletion of a largest source arm and its entire bundle, or of a largest sink arm and its entire bundle, gives trees that satisfy the sharp Sumner bound. If
[
 P_Xle2x+1,qquad P_Yle2y+1,
]
then the original tree satisfies the sharp Sumner bound. Thus a smallest counterexample among all oriented trees of diameter at most five, if bare fully crossed, has a sign whose queue exceeds its first term by at least two. In particular at least one queue has a nonfirst maximizing index.

This is a new necessary condition on a smallest counterexample, not an unconditional assertion that all these specified trees are solved independently of their smaller bodies. Both deleted trees are connected and have diameter at most five; induction on order makes the smaller-body premise automatic for a *smallest* counterexample.

**Degree floors.** Let p have maximum outdegree m. Its outdegree is at least N, by averaging in the even tournament. If m≥2(n−y−1)−2, embed the smaller source-deleted tree inside its actual out-neighborhood, then place p at the deleted root, whose designated center and surviving tree do not change labels. At most n−y−1 successors of p were used; m≥N leaves at least y successors for the pending leaves. The same argument at maximum indegree deletes a largest sink. In an avoiding host we obtain
[
 delta^-ge 2y+2,quad delta^+ge2x+2,
 qquad 2max(x,y)le N-2.                 	ag{1}
]
The last inequality holds because the minimum of either signed degree is at most N−1 in a tournament of even order 2N.

**Dominant-pair alternative, with actual centers.** If x,y≥2 and (W=V-x-yle 2min(x,y)-q+1), then the degree floors imply both minimum semidegrees are at least W+q+1. Choose p of maximum outdegree m and r of maximum indegree j as those two original roots. They are distinct, since otherwise all scores would coincide, impossible at even order. Let S=N⁺(p)∖{r}, H=N⁻(r)∖{p}, so |S|≥m−1, |H|≥j−1 and m,j≥N.

If their designated centers are distinct, one needs either an S→H edge or an H→S edge, according to their original roles. If the former is absent, |S∩H|≤1 and S∖H receives from all H. By internal degree averaging some such vertex has indegree at least |H|+ceil((m−3)/2)>j, since n≥8 in this branch. If the latter is absent, S∖H instead sends to all H. Thus (mge j-1+(m-3)/2ge N-1+(m-3)/2), so (mge2N-5). But (1) gives (mle (2N-1)-(2y+2)le2N-7), a contradiction.

If both roots use the same designated center, seek S∩H. If disjoint, their sizes are both exactly N−1, m=j=N, and p→r. Then all outdegrees are N−1 or N with exactly N of each. Some maximum-indegree vertex r' sends to some maximum-outdegree vertex p', since otherwise every N-outdegree vertex would use all its successors across the cut and have no internal out-edge. For this replacement pair its pools have size N each and are among 2N−2 other vertices, so they intersect. Put the designated center in the actual intersection and choose the other center in the required sign-neighborhood, possible by a minimum semidegree of at least 6 after deleting occupied roots.

In all cases put every other arm root greedily at a signed neighbor of its *own* center, using the minimum floor (W+q+1). After removal of all q+2 core images, each small leaf parent has at least W appropriate remaining neighbors (the parent's own image does not count against its sign-neighborhood). Place the W small leaves first. Each of the two designated large roots had degree at least N, so had at least (N-(q+1)=V) appropriate seats outside the core before the leaf phase. Their two large bundles then both fit greedily, independent of overlap. Thus an avoiding host with x,y≥2 must have (W>2min(x,y)-q+1).

**All good and compatible if not dominant.** By the queue hypotheses and the degree floors, *every* host vertex is good in the aggregate sense: indegree≥P_Y+1 and outdegree≥P_X+1. Put (R=T-P_X-P_Y). For a good edge, split the other vertices into the two common classes and two mixed classes. If the maximum of its mixed class sizes is at most R, the disjoint queue reservations of the binless good-edge theorem embed the entire tree on its original roles. This uses disjoint actual star placements, not just a degree comparison.

Specialize the previous binless criterion to the entire population k=M=2N. The floor bounds in that criterion are H_k=N² and H_{k−1}=N(N−1), and the number of pairs is N(2N−1). The exact sufficient condition reduces to
[
 (3N-2)R>2N^2-5N+1.                         	ag{2}
]
For transparency, the unrestricted mixed sum is at most (2N^2(N-1)), the sum of unadjusted score gaps at most (N^2(R-1)), and the absolute gap of mixed counts differs from the score gap by at most one per pair. If every mixed maximum were at least R+1, twice their sum would be at least (2N(2N-1)(R+1)), contradicting (2).

If x,y≥2, write S=x+y, Z=N−2=V+q−1. Failure of the dominant alternative means (S+2min(x,y)<Z). By (1), (min(x,y)=S-max(x,y)ge S-Z/2), so (3S<2Z), hence (3Sle2N-5). From P_X+P_Y≤2S+2 we obtain (3Rge2N-2). This implies (2), since
[
 (3N-2)(2N-2)-3(2N^2-5N+1)=5N+1>0.
]

If the smaller maximum is 1, its entire list consists of ones, and its queue is twice its arm count. Being near-first forces that count to be one and its queue to be 2. By (1) the other queue is at most N−1. Hence R≥N−3, which implies (2) whenever N>5, since the difference at this lower bound is ((N-1)(N-5)>0). For an exact diameter-five tree N≥5; N=5 forces two unit arms and gives R=4, which also satisfies (2). Trees of diameter at most four were already covered by the exact upper bound. This completes the near-first theorem.

### An unconditional hereditary family

Call a decreasing finite positive list *suffix-near-first* if each nonempty
suffix starting at j has queue at most 2f_j+1. The condition is preserved
when a largest item is removed. If both signed lists are suffix-near-first,
our theorem is unconditional, by ordinary induction on the total number
of arms. Each largest-arm deletion still satisfies the same suffix
condition and has smaller arm count. If one sign is empty after deletion,
apply the previously proved arbitrary one-direction, bare-center theorem;
if the diameter is at most four, apply the verified diameter-four theorem
directly. Center attachment labels are inherited exactly. This gives
arbitrarily many arms, no relation between the two lists, and arbitrary
footprints at both centers.

For example the condition holds when adjacent decreasing sizes have ratio
at least four in each sign, with independent starting masses and lengths.
Indeed on any suffix starting at size f, the sum of later sizes is at most
f/3. The sum of their masses (sizes plus one) is at most 2f/3 because all
sizes are positive. The queue term of any later item of size g≤f/4 is at
most f+1 plus that total later mass plus g−1, hence at most 2f+1. The first
term is 2f. The factor-four condition is merely an example, not needed
for the exact hereditary statement.

## 2. An infinite actual tournament obstruction to the aggregate criterion

Let p be any prime congruent to 3 modulo 4, write p=4m+3, and assume m≥5. On the integers modulo p orient i→j when j−i is a nonzero square. Since −1 is a nonsquare, this is a tournament, and every vertex has exactly 2m+1 out-neighbors. Delete the vertex 0. The host has 4m+2 vertices.

The directed tree has c→d, a source attached to c and a sink attached to d, each with m−1 leaves of its prescribed crossing sign. This is a genuine diameter-five tree: a source leaf to a sink leaf is a path of length five. It has order 2m+2, so the host has exactly 2n−2 vertices. Both queues equal 2m−2, and **every** host vertex is good since after deletion every outdegree and indegree is either 2m or 2m+1. Here T=4m and R=4.

Every edge of the full prime-order tournament has common predecessor and common successor classes of size m. Normalize the edge to 0→1 by translation and multiplication by a nonzero square. Write χ for the quadratic character, with χ(0)=0. The sums of χ(z) and χ(z−1) for z≠0,1 are −1 and +1. The product sum is −1, because the number of solutions to t²=z(z−1) is p−1: the invertible change of variables ((2z-1-2t,2z-1+2t)) gives exactly the pairs with product 1. Expanding the character indicators for either two plus signs or two minus signs gives (p−3)/4=m. The mixed classes consequently have sizes m,m+1, since each endpoint has outdegree 2m+1 and one sees the center edge outgoing. Deleting one vertex leaves mixed maximum at least m>4. Moreover each common class has size at most m<2m−2, so both deficits are positive. Thus for **every** candidate good edge the necessary-and-sufficient budget condition of the conservative sign reservation fails: the aggregate good-edge criterion has no witness, even with all host vertices good.

This is not a counterexample to Sumner, and not an obstruction to an arbitrary embedding through every edge. In fact the tree embeds by the dominant-pair branch above (W=0 and both smaller bodies have diameter at most four). The included control finds and verifies an actual embedding directly for p=23, verifies all category sizes and every failing good-edge test for several primes, and exercises the near-first scalar argument. The analytic proof is not Lean-verified. A remaining arbitrary-case task is to handle at least one significantly nonfirst queue, or nonbare sign patterns escaping the shifted median windows.
