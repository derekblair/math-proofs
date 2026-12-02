# Diameter-five trees: four local forest queues

Let a tree have adjacent centers c→d, no leaf at either center, and both directions of arms. Every arm entering its center has a nonempty bundle of outgoing leaves, and each arm leaving its center has a nonempty bundle of incoming leaves. Write A,B for the counts of entering/leaving arms; write Y,X for their leaf totals respectively. Thus n=X+Y+A+B+2. There are four roles: entering or leaving at c or at d. A role may be empty.

For a role i let m_i be its number of vertices including arm roots, and let q_i be its single-sign forest queue: for bundle sizes b_1≥...≥b_k≥1, set
`q_i=max_j (2 b_j + sum_{r<j}(b_r+1))`, or zero for an empty role. Then m_i≤q_i≤2 sum b_j. In any set of q_i vertices eligible to host that role, choose each root with at least b_j neighbors of its required sign in the remaining tournament, possible by degree averaging on at least 2b_j seats. Greedily attach that star's leaves, and continue. All chosen vertices belong to the eligible set.

Choose nonnegative thresholds U for entering roles and V for leaving roles. For each pair of roles i,j at different centers, require either
`threshold(i)≥q_i and threshold(j)≥q_j+m_i`, or the reverse with i and j swapped. Also require every individual threshold to be at least that role's queue independently. For example take U to be the maximum, over entering roles i, of q_i+max(other-center masses), and likewise V over leaving roles. In the theorem below U,V may be smaller whenever all four ordering tests hold.

**Theorem.** If
`U≤X+Y+A−1 and V≤X+Y+B−1`,
the tree embeds in every tournament of order 2n−2. In particular it does so if each center's entering and leaving arm bundle multisets are identical locally, even if the two centers have unrelated multisets.

## Two good pivots

Call a vertex good if its indegree is ≥U+1 and outdegree ≥V+1. Given any two good vertices, use their directed edge for c→d. Put T=2n−4 and partition the other T vertices into the four categories (common predecessor, common successor, the two possible mixed incidences) of the center images. Every category is eligible for exactly two roles, one at each center.

Attempt to reserve disjoint full q_i-seat pools for the four roles using capacitated Hall, i.e. ordinary Hall on q_i copies of each role. For a set of roles the condition is that its union of eligible seats has cardinality at least the sum of its demands. Individual inequalities hold by goodness, even after excluding the other center. Any three roles see every category; two roles at one center also see every category. The sum of all demands is at most 2(X+Y)≤T. Thus if Hall fails, it fails for a pair of roles i,j at different centers. Their union sees every category except a single category C, so
`|C|>T−q_i−q_j≥q_k+q_l`
where k,l are the complementary roles. This category is precisely the one eligible for both complementary roles and neither failing role. Use the assumed valid two-role ordering to pack i,j completely outside C: after the first finishes, at most m_i (or m_j for the reverse ordering) seats have been used from the second's neighborhood. Now fill k,l inside untouched C using disjoint q_k,q_l allocations. If Hall holds instead, independently fill the four allocated pools. Both procedures respect the fixed role ownership.

## At most one good pivot

Let D=2n−3 be the total semidegree of each host vertex. All nongood vertices lie in H (indegree ≤U) or L (outdegree ≤V). The two classes are disjoint because U+V≤2(X+Y)+A+B−2<D. By induced averaging, |L|≤2V+1 and |H|≤2U+1. Subtract these upper bounds and at most one good vertex from the host order, giving |H|≥2A+2 and |L|≥2B+2. Every H has outdegree ≥D−U≥n−1; every L has indegree ≥D−V≥n−1. Also either |H|≥V+A or |L|≥U+B, since otherwise their sum is at most U+V+A+B−2, less than 2n−3.

In the first case embed the two centers and all B leaving arm roots in L: this is an oriented tree on B+2 vertices, diameter at most three, so its capacity is at most 2B+2 by the [diameter-four theorem](../sumner-radius-two/PROOF.md). Each center has at least |H|−V≥A predecessors in H, so choose all entering arm roots greedily there. The second case is dual. From each arm root's appropriate sign-neighborhood exclude A+B+1 other core vertices, leaving at least X+Y free seats. Greedy attachment of the X+Y original leaves finishes the embedding.

## Mirrored lists

Write Q_c,Q_d,M_c,M_d for the common queue and common mass of the two roles at each center. Then U=V=max(Q_c+M_d,Q_d+M_c) passes all local ordering tests. A=B, X=Y, and Q_i and M_i are individually at most twice the leaf total at that center in one sign. Hence U=V≤2X=X+Y≤X+Y+A−1. This needs no similarity between the multiset at c and at d and no category-size, score-balance or arm-count condition.

This packet only adds the stated sufficient classes, not all diameter-five trees or a Lean proof. The proof uses the diameter-four result in the sparse-score branch.

For a genuinely unmirrored family, choose integers 1≤r<s≤2r. Give c one entering r-leaf arm and one leaving s-leaf arm; at d exchange these multiplicities. Then A=B=2 and X=Y=r+s. All four robust pair tests hold for U=V=3s+1 (each local queue ≤2s, each local mass ≤s+1), and 3s+1≤2(r+s)+1. Arbitrarily large values are allowed, and neither center has mirror multisets. The construction works with any orientation of the center edge.

Scope context: the all-order diameter-four theorem supplies only the small skeleton argument above; it cannot be directly applied to the complete diameter-five trees. Kühn, Mycroft and Osthus, [A proof of Sumner's universal tournament conjecture for large tournaments](https://arxiv.org/pdf/1010.4430), Lemma 6.5, analyzes a two-vertex Δ-core with large-order hypotheses; that weighted core is not the unweighted adjacent center pair here. No priority is asserted.

## Reproduction

Run `sh replay.sh` for exact pool-allocation and asymmetric-family controls. These checks support the analytic proof above; no bounded test is used as an all-orders inference.
