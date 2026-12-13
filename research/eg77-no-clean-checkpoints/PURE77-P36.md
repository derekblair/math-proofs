# Two restrictions on the remaining pure (36,32) core

These are additional local restrictions after the reduction to (36,32) in [PURE-LOW.md](PURE77-LOW.md). The case (36,32) remains open. Use the earlier radius-four tree, full-line and high-guard definitions. With 36 plus points and 32 cubic minus lines, there are 24 cubic and 12 deficient plus points.

## Every 000 root has three high guards, including a 022

There are five exterior points and 17 outside lines. Write F for the number of full lines. Exterior incidences are at most 15, and full lines inject into four grandchild pairs, so 2≤F≤4. If the full vectors vary, every cubic exterior meets a line with at least two exteriors. For k cubic exteriors the incidence budget is 10+k, while at least 13 lines have exterior incidences. If there are b double- and c triple-exterior lines, b+2c≤k−3. The cubic-exterior obstruction yields k≤2b+3c≤2(k−3), impossible with k≤5. Thus full vectors are constant.

If F=2, all five exterior points have degree three and all nonfull lines are singleton-exterior lines. At each of the five points the three singleton lines use the three different branch pairs and use opposite halves wherever those pairs share a branch. In the binary half-choice notation (a,b),(1−a,c),(1−b,1−c), any two of the five triples differ in at most one coordinate (otherwise the corresponding pair of singleton lines gives a C16). A binary cube subset of diameter at most one shares two fixed coordinates. The associated branch pair of singleton lines therefore uses the same two halves for all five exteriors, which cannot inject into four grandchild pairs. Hence F≥3.

Each of the three inactive zero halves has at most five outside lines by disjointness of nonempty exterior sets, so all three give high guards. A 012 guard needs five incidences and a 022 needs four. No line meets two inactive halves: a singleton-exterior line meeting both differs in two halves from a full line and gives a C16, while a double or triple cannot meet two halves. With only 17−F≤14 nonfull lines, at least one of the guards is a 022 (at least two when F=4).

## An unguarded 001 root cannot have varying full vectors

A 001 root has seven exterior points and two healthy zero branches. If full vectors vary, some zero branch is fixed. Its inactive half needs at least six lines if unguarded, and these lines have pairwise disjoint nonempty exterior sets. With at most seven points, at least five of the lines would be singletons. A singleton using this inactive half cannot use the varying branch or the other fixed inactive half: either choice differs twice from an appropriate full line. Thus all five use the fixed active half in the other fixed branch, past the four-grandchild-pair injection. Consequently an unguarded 001 can only occur with no full lines or constant full vectors.

## Reduction if every 001 were guarded

Write R=n012 and T=n022. If every 001 had a high guard, the 000 restriction gives n001+3n000≤2(R+T), since each guard has a unique zero line with at most two low roots. Summing digits gives at least 48−n001−2n000+R+2T≥48+n000−R. The deficient-slot identity gives the same sum as 48−2p2−6p3, while R≤p2. Hence n000=p2=p3=R=T=0; the guard premise then gives n001=0. Equality forces every cubic word to be 011. This is an implication, not a proof that all 001 are guarded or that the remaining all-011 roster is realizable.

In the conditional all-011 case the core has an exact alternative description. The 24 cubic plus points form a simple 2-factor, since each type-one line supplies one edge through its two cubic neighbors. Each cycle length is at least five because its corresponding cycle in the incidence graph is twice as long. Subdivide all 24 edges once to restore the type-one lines. The 12 deficient plus points pair those 24 type-one lines, giving a perfect matching whose edges are each subdivided once. The eight type-zero lines partition the original 24 points into disjoint triples, each with a new common neighbor. Conversely these data recover the incidence graph and its degree profile; the resulting graph still has to pass the C4/C6/C8/C16 exclusions. The support count is 26 cycle-length partitions before these remaining tests. This is a potential exact search parameterization, not a claim to have exhausted the partitions.

Run the companion control to check the small exterior inequalities, the aggregate guard implication, and the partition count.

## If there is at most one unguarded 001

Let B count 001 roots having no high guard, and G count the guarded 001 roots. The same incidence estimate gives G+3n000≤2(R+T); hence the sum of cubic word digits is at least 48−B+n000−R. Comparing it with 48−2p2−6p3 gives

`B ≥ n000 + 2p2 − R + 6p3 ≥ n000 + p2 + 2T + 6p3,`

since p2≥R+2T. In particular, a 000 forces at least five unguarded 001 roots: it forces T≥1 and p2≥2. For B=1, there is no 000, T=p3=0 and p2≤1. If p2=0, there are no high guards, so there is exactly one 001. Slots only use 0 and 1. With 24 cubic words and sum 48, the remaining words are 22 copies of 011 and one 111. If p2=1, then R=1 is forced and the same bound is sharp. There must be two guarded 001 in addition to the unguarded one; otherwise the digit sum is already too large. The sole 012 consumes the type-two slot, and the other 20 words are 011. These two guarded 001 share the unique zero line of the sole 012. The table is a necessary roster reduction, not a contradiction for either roster.
