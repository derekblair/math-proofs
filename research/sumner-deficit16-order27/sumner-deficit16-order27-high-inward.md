# All four exceptional inward shapes at order 27 and host 51

At deficit 16 the marked vertex p has eleven inward branches, with fourteen excess units and one reserved outward leaf. There are 501 allowable inward size partitions. Using the verified universal capacities (U_b=2b-2) for 2≤b≤15 and (U_1=1), the exact centered test misses precisely [13] at inward excess 12, [14] at 13, [2,14] at 14, and [15] at 14. The remaining outward patterns in these cases have total orders 3, 2, 1, 1 respectively. The first of these is three singletons or one singleton and an order-two branch. The other three are all singletons.

## A degree-deficit repair

Given p, let S be its set of in-neighbors in the working subtournament H, and m=|S| its maximum indegree. To repair a large incoming branch B of order b, delete k distinct nonroot leaves of B. A vertex of H is low if its indegree is at most b−2. There are at most floor((m|H|−|H|(|H|−1)/2)/(m−b+2)) low vertices. Embed the reduced B in S after excluding the low set, provided the certified reduced-tree cap fits.

Every parent of a deleted leaf stays in this copy. For a source leaf pointing to its parent, that parent has indegree at least b−1. At most b−k−1 of its predecessors already lie in the smaller copy, and p cannot be among them since the parent image belongs to S. For a sink leaf, the working minimum outdegree below is at least 22. Even excluding p and all other vertices used by the reduced branch, there are at least k possible neighbors in the right direction. Greedily choose separate seats for the k leaves. The specified root stays in S. At most b vertices of S are used, and the remaining required inbound jobs fit in the listed margins. Outbound seats are left unused until the end.

## A single order-15 branch

The remaining incoming jobs are ten singleton leaves, so 25 compatible places suffice after repair. If some p has indegree at least 28 and a successor, put B into its incoming set using the internally verified 28-seat atlas. Otherwise, delete the only global sink if present and work in H on 50 or 51 vertices with indegrees at most 27. The possible maxima are m=25,26,27. Reserve the deleted sink for p's outgoing leaf if it exists. Otherwise at least 23 vertices point out from p and at most k are used for leaf replacement.

| Working order | m | max low | remaining S | number k of deletions under unrestricted caps |
|---:|---:|---:|---:|---:|
| 51 | 25 | 0 | 25 | 2 |
| 51 | 26 | 3 | 23 | 3 |
| 51 | 27 | 7 | 20 | 4 |
| 50 | 25 | 2 | 23 | 3 |
| 50 | 26 | 5 | 21 | 4 |
| 50 | 27 | 8 | 19 | 5 |

For at most three leaves the path or three-leaf result embeds B directly within S. If there are at least six leaves, at least five are nonroot and all table entries work. Four-leaf branches embed directly whenever m=27 by the Dross–Havet cap 27. For four leaves at |H|=50,m=26, use three deletions and the independently verified 21-seat bound for order 12 with at most four leaves. All other four-leaf rows use at most three deletions. For five leaves in the last row, use four deletions and the verified order-11 at-most-five-leaf cap 19. Other five-leaf rows need at most four. Removing leaves does not increase the unrooted leaf count: a deleted leaf either decreases it by one or replaces itself by its parent. These variants therefore qualify even if the specified root is a leaf.

An exact full mask scan and actual median-core replay prove the two special caps. For b=12, leaf≤4 and host 21 the first test leaves 1,170 reversal orbits. Of these, 627 pass recursive spines and 543 pass adaptive checks with 2,153 literal comparisons. For b=11, leaf≤5 and host 19 the analogous 1,410 orbits split into 481 recursive spine successes, 928 successes through adaptive width six, and one width-seven success. The last is the rooted-free five-times subdivided star with both arcs pointing into each middle vertex. Its 1,343 exact median patterns all pass in host 19. Every proof uses the actual finite host. The two exact controls are in the saved order-15 weighted mask and generic adaptive scripts. [Dross–Havet](https://arxiv.org/abs/1812.05167), [Céroi–Havet](https://www.sciencedirect.com/science/article/pii/S1571065304002604)

## A single order-14 branch with two outward leaves

If some p has 26 incoming seats and two successors, use the universal branch cap directly. Otherwise all vertices with indegree at least 26 have outdegree at most one, so there are at most three of them. Delete them and work in H on 48–51 vertices, with maximum indegree m in {24,25}. Require b=14 in the repair. The possible remaining S sizes after excluding low are at least 24,24,24,22,22,20 for (51,25),(50,25),(49,24),(49,25),(48,24),(48,25). The capacities of B−k at k=1,2,3 are 24,22,20. At most three nonroot leaves are required; if B has at most three leaves it embeds directly in S. There remain ten in-seats for p and at least two out-seats in H after any extensions.

## Order-14 plus order-two inbound

Use the same direct high case with indegree at least 26 and one successor, else remove the only possible global sink. The working tournament has 50 or 51 vertices, maximum indegree 25 and at most one vertex with indegree ≤12. One nonroot leaf deletion gives order 13 and cap 24, so repair B in the 25-in-neighbor split. At least eleven incoming places remain, which fit the nine ordinary leaves and the arbitrary order-two rooted branch. The outgoing p-leaf fits as above.

## A single order-13 branch

If some p has at least 24 in-neighbors and three successors, use the verified order-13 cap, then embed its small outward forest in three out-neighbors. Otherwise vertices of indegree at least 24 have outdegree at most two, so their group has at most five members. The complement has indegree at most 23 and hence at most 47 vertices, so the high group has size four or five. The complement is regular in the four-vertex case and has all 23 incoming neighbors within it, so it dominates the high group. In the five-vertex case the high group uses all of its outdegree internally by degree averaging and is again dominated by the complement. The latter has 46 or 47 vertices, maximum indegree 23 and at most one vertex of indegree ≤11. One leaf deletion leaves order 12 and cap 22, so the repair fits. Ten incoming places stay unused, and three high-group vertices supply the outward singleton reserve and either of its two small forest types.

This exhausts the inward exceptions. The separate outward and low-excess parts determine whether the full order-27 bridge closes. The exact finite census target is 5,536,582,331 qualifying classes. [Previously verified order-28 bridge](https://github.com/derekblair/math-proofs/pull/234)

## Exact replay commands for the two few-leaf capacities

Use the two saved sources `sumner-order15-weighted-spine-mask.js` and `sumner-order15-atlas-refine.js`. In both sources replace the capacity substring `0,1,2,4,6,8,10,15,16,18,19,21,22,24,26` with `0,1,2,4,6,8,10,12,14,16,18,20,22,24,26`. Those are the already verified order capacities, and the replacement also keeps the final 36 for order 15 in the adaptive source. Save these working copies as `mask-cap.js` and `refine-cap.js`. The input words already carry unrooted witnesses and leaf counts. The first JSON line carries the mask summary, which the adaptive source ignores.

```sh
node mask-cap.js 12 21 2 4 --residue | node refine-cap.js 21
node mask-cap.js 11 19 2 5 --residue | node refine-cap.js 19
```

The second invocation reports its single genuine width-six residue in `unresolved`. Write that row as a one-line JSON file, then replace the adaptive source's `[3,4,5,6,7,8]` CLI array by `[7]`, save as `refine-cap-seven.js`, and run `node refine-cap-seven.js 19 --wide < residue.jsonl`. It reports one adaptive width-seven success and 1,343 model comparisons. All independent median-model set checks remain in the source.
