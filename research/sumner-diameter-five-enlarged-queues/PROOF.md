# Wider four-queue bound for fully crossed diameter-five trees

For bare centers c→d, take source arms that point into their centers and out to their leaves, and sink arms with both directions reversed. Let A and B count source and sink arms, F count all original leaves, and a=A+B. Assume A,B≥1. The four-queue theorem still works with the following enlarged thresholds for entering and leaving roles:

`U=F+A+floor((B+1)/2), V=F+B+floor((A+1)/2)`

This holds whenever at least one sign has an arm at both centers, or F≥a+2. The preceding maxima were F+A−1 and F+B−1. Keep the original queue demands and cross-center ordering tests. The new proof is self-contained once the two-good-vertex queue argument is established. The improvement differs from the earlier arbitrary four-bundle result because it allows unbounded numbers of arms in a role. See the [previous four-queue theorem](../sumner-diameter-five-four-queues/PROOF.md).

### Exact statement and proof

For a role with sorted leaf sizes b₁≥…≥bₖ, write m=Σ(bⱼ+1) and q=maxⱼ(2bⱼ+Σᵢ<ⱼ(bᵢ+1)), with m=q=0 for an empty role. Every individual q must fit its own threshold. For each pair i,j of roles across different centers, require qᵢ+mⱼ to fit i's threshold or qⱼ+mᵢ to fit j's threshold. The theorem embeds the tree on n=F+a+2 vertices into every tournament on N=2n−2 vertices.

**One-sign core lemma.** For c→d with K≥1 leaves all entering their assigned centers, any tournament of order C=2K works if each center has at least one such leaf. In every assignment, C=2K+2 works. Write C=2r. There is a vertex of indegree ≥r. If two exist, use their edge c→d. The pool for c has size at least r≥K and the pool for d, excluding c, has size at least r−1. The latter meets d's demand since that demand is at most K−1 in the 2K case and at most K in the 2K+2 case. If exactly one exists, equality in the degree sum forces it to be a universal sink and all remaining degrees to be r−1. Use that sink as d and take any c. The c pool meets c's demand and the d pool has size at least K. The two pools satisfy Hall in both cases. Reverse all arcs for a one-sign core with leaves leaving their centers.

**At least two good vertices.** Call a vertex good when its indegree is ≥U+1 and outdegree ≥V+1. Choose an arc between two good vertices. The existing capacitated Hall argument applies with the enlarged U,V. Each role individually has at least q seats, and the total request is at most 2F. Same-center pairs and all sets of at least three roles see all four incidence categories among the remaining vertices. If Hall fails for a cross-center pair, the excluded category has at least the combined q of their complementary roles. Place the failing pair in an order that the thresholds allow. This consumes only actual masses and uses no vertices in the excluded category. Place the complementary roles disjointly inside their untouched category. Queue filling uses the induced degree average for each next bundle.

**At most one good vertex.** Let H have indegree ≤U, L have outdegree ≤V, and let h,l,g be the sizes of H,L, and the good set. These classes partition the host since U+V≤2F+2a<2F+2a+1. Put s=floor((B+1)/2) and t=floor((A+1)/2). Averaging in L gives l≤2V+1, so h≥2A−2t≥A−1. If h=A−1, equality requires g=1 and l=2V+1. The degree sum inside L then exhausts all its outgoing capacity, so H and the alleged good vertex send into all of L. The good vertex has indegree at most h≤U, a contradiction. Thus h≥A. The dual gives l≥B.

There are at most l(V−(l−1)/2) arcs L→H, since the edges within L already use l(l−1)/2 outgoing incidences. As l=N−h−g and g≤1, this bound is at most l(h−2A+2t)/2≤l(h−A+1)/2. A vertex of L with fewer than A predecessors in H sends at least h−A+1 arcs into H. At least half of L therefore have ≥A predecessors in H. Dually, at least half of H have ≥B successors in L.

Let C_H be 2A if the entering sign is present at both centers and 2A+2 otherwise. Define C_L similarly with B and the leaving sign. If neither filtered class supports its one-sign core, then h≤2C_H−2 and l≤2C_L−2. With zero or one unsplit sign these imply h+l≤4a, whereas h+l≥2F+2a+1≥4a+1. With two unsplit signs, h+l≤4a+4, whereas F≥a+2 gives h+l≥4a+5. Thus one filtered class embeds the centers and every arm root of its sign. Greedily assign the other sign's roots at the appropriate center from the opposite class. Every H root has outdegree ≥N−1−U≥n−1, since s≤B. Every L root has indegree ≥N−1−V≥n−1, since t≤A. Removing the other a+1 core images leaves ≥F eligible vertices for each original leaf bundle. Greedy attachment finishes.

### Unbounded witness on the new threshold

For k≥2 use the role lists `([1,1],[1],[1 repeated k times],[L,1 repeated k−1 times])` in order c-source, c-sink, d-source, d-sink. Here L=3k+3+floor((k+3)/2), A=k+2, B=k+1, and F=L+2k+2. The queues are 4,2,2k,2L and the fourth mass is L+2k−1. The fourth queue equals the new V and exceeds the old V by 1+floor((k+3)/2). For all four cross pairs, seat the d role first, making the c requirements 2k+4, 2k+2, L+2k+3, or L+2k+1 in the relevant threshold. The large sink also falls short of the immediate maximum-degree reduction since 2L<F+a−1, and no source arm has two leaves for the earlier dominant-pair lemma.

## Replay and scope

Run `node control.js`. Cold replay checks exact finite one-sign core cases, low-good-vertex embeddings, and the stated unbounded boundary family. The analytic proof does not assume a finite size cutoff. [Kühn–Mycroft–Osthus](https://arxiv.org/abs/1010.4430) already prove the full bound for sufficiently large trees; this is a size-uniform argument for the stated subclass, with no priority or formal Lean claim.
