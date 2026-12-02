# All bare-center four-arm diameter-five trees

Every bare two-center diameter-five oriented tree with one source arm and one sink arm at each center satisfies the Sumner bound for arbitrary positive leaf bundle sizes. An arm consists of a root and its leaves. A source arm sends to its center and all its leaves. A sink arm receives from its center and all its leaves. This resolves the unequal four-arm cases left by the four-queue theorem, including the swapped family with larger size greater than twice the smaller one. The only smaller-tree dependency is the [five-vertex fork theorem](../sumner-five-fork/COMPLETE.md), with smaller cores also covered by the prior radius-two result. [Four-queue theorem](../sumner-diameter-five-four-queues/PROOF.md).

## Shared degree reduction

Let the central arc be c→d and let a be the number of arm roots. Write F for the total leaves, n=a+2+F, and use a host on 2n−2 vertices. For a source arm with y leaves, a vertex of outdegree at least max(n−1, 2(n−y−1)−2) can host its root. Embed the remainder of the tree in its out-neighborhood by the Sumner bound for the tree after removing that arm and its leaves. The n−y−1 occupied vertices leave at least y unused out-neighbors. For a sink arm with x leaves use the converse. If neither high-degree step applies, the maximum outdegree is at most 2n−2y−5, the maximum indegree is at most 2n−2x−5, and the minimum indegree and outdegree are at least 2y+2 and 2x+2 respectively. In the four-arm application each deleted tree has the five-vertex fork as its full non-leaf core: the center from which an arm was removed retains one arm, and the other retains two. The remaining bundles are positive.

## Two dominant arms with opposite signs

Suppose x,y≥2 and W=F−x−y≤2 min(x,y)−a+1. The reduction above and the following proof give the Sumner bound if both deleted trees satisfy it. The W other leaves may take arbitrary signs and attach to arm roots or centers.

In the low-degree case pick p of maximum outdegree Dp for the designated source root and r of maximum indegree Dr for the designated sink root. Both degrees are at least n−1. The extrema are distinct since otherwise all outdegrees would coincide in an even tournament. Set S=N⁺(p)∖{r} and T=N⁻(r)∖{p}. Their sizes are at least Dp−1 and Dr−1.

- If p must send to d and c must send to r, find a T→S edge for c→d. If absent, |S∩T|≤1 and S∖T sends to all T. Some vertex there sends to at least ceil((Dp−3)/2) others there by averaging. Thus Dp≥|T|+(Dp−3)/2 implies Dp≥2n−7, contradicting Dp≤2n−2y−5.
- If p must send to c and d must send to r, find an S→T edge. If absent, |S∩T|≤1 and every vertex of S∖T receives from all T. Some vertex there has indegree at least |T|+ceil((Dp−3)/2)>Dr, since |T|≥Dr−1 and n≥8.
- If both arms use the same center, seek h∈S∩T. If disjoint, counting the 2n−4 available seats gives |S|=|T|=n−2, Dp=Dr=n−1, and p→r. The host is near-regular. Its two classes P and R of maximum outdegree and maximum indegree each have n−1 members. Some r'∈R sends to some p'∈P. If all edges went P→R, each vertex of P would have used all its outdegree across the cut, which is impossible within P. Use the pair p',r'. Their pools omit neither other root and hence intersect by size. After choosing h, seat the other center by its required semidegree, excluding the two occupied root images.

The minimum semidegree is at least a+1+W. Greedily seat the other a−2 arm roots at their signed central neighbors. Outside the a+2 core images, each parent of a small leaf has at least W compatible vertices, so seat all W small leaves first. Each designated root has at least n−1−(a+1)=F compatible vertices outside the core, so both remaining bundles can be filled greedily. In particular, for any smallest counterexample within diameter at most five, every opposite-sign pair of uniformly signed arms with x,y≥2 must violate W≤2 min(x,y)−a+1, since the deleted trees are smaller and stay within the diameter class.

## Large arms of one sign in the four-arm case

Write the source sizes as y₁≥y₂ and let X be the sum of the sink sizes. If 2y₁−3≥X, apply the degree reduction with y=y₁ and x the largest sink size. Reversal gives the corresponding assertion for a large sink. In the low-degree case, place the source root attached to c at a vertex p of maximum outdegree Dp, regardless of which bundle is larger. Place the source root attached to d at another vertex b of outdegree at least n−2. Such a b exists by averaging. With at most one vertex above n−3 the mean would be at most n−3+n/(2n−2)<n−2.

Let C=N⁺(p)∖{b} and D=N⁺(b)∖{p}. Find a C→D edge c→d. If absent, |C∩D|≤1, and D∖C sends to all C, giving a vertex of outdegree at least Dp−1+ceil((deg⁺(b)−3)/2)>Dp. Select the sink root at c first and the sink root at d second. At c, p enters c, leaving at most two occupied out-neighbors. At d, c and b enter d, again leaving at most two occupied out-neighbors. The minimum outdegree is at least 2x+2≥4. Each sink root has at least 2y₁−3≥X available in-neighbors outside the six core images, so attach all sink leaves first. The source image b has at least n−7=F−1≥X+y₁ out-neighbors outside the core, enough for its bundle after the sink leaves. The source image p has at least F such neighbors, enough to finish.

## Exhaustion by inequalities

For each cross-center pair of arms of sizes u≥v the old theorem can process the larger queue first with budget max(2u,u+1+2v). Each sign has two arms and the two budgets may both be F+1. Hence it suffices that 2u≤F+1 for each arm and u+2v≤F for every cross-center pair. If the first inequality fails, a largest arm M has 2M−3≥F−1, at least the whole opposing leaf total. Use the large-arm proof. If only the second fails, let W be the sum of the two complementary sizes. Then v>W≥2. If the failing pair has one sign, W is the opposing leaf total, so 2u−3≥W. If the pair has opposite signs, 2v−3≥2W−1≥W. Use the dominant-pair proof with a=4.

## Exact supplementary replay

Run `node dominant.js` and `node trichotomy.js` with Node.js. The checks exercise all 390,625 positive size quadruples up to 25 and selected exact host embeddings. The analytic proof applies without a size bound; the controls are not the proof. Neither the general diameter-five result nor these statements have been checked in Lean. No priority claim.

## Scope relative to prior work

[Kühn, Mycroft and Osthus](https://arxiv.org/abs/1010.4430), Theorem 1.1, prove the full statement for sufficiently large order; the point here is a size-uniform elementary argument for the exact four-arm class. [Ai and Lian](https://arxiv.org/abs/2608.11667) give the sharp bound for bi-arborescences and a general finite bound; the four-arm trees here contain source-to-center and source-to-leaf forks at both centers, so they do not have a working bi-arborescence root. The earlier queue proof in this PR is used only where its stated budget permits.
