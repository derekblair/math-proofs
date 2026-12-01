# Restoring the order-30 deficit-18 direct-arm lane

The host has 57 vertices. In the zero-inward-excess normalized tree, the hub p has twelve incoming singleton leaves and an outgoing reserve singleton. A selected outward directed arm starts at p and excludes the reserve. If B is an inward off-arm component of order b attached at depth i≥1, its size and the i path vertices spend at most the remaining 16 vertices, so b+i≤16. Its sufficient left surcharge is U_b−b+ceil(i/2), where U_b is a verified rootless capacity. With U_b=b for b=1,2 and U_b=2b−2 for 3≤b≤15, the complete list of pairs with surcharge over twelve is:

| B order | depth i | surcharge | unused vertices out of 16 |
|---:|---:|---:|---:|
|13|3|13|0|
|14|1|13|1|
|14|2|13|0|
|15|1|14|0|

If the listed pairs are absent, place all remote left branches before the twelve p-inleaves. At every preceding cumulative remote prefix at least twelve left vertices of mass remain; this absorbs its surcharge. The hub leaves at offset zero finish the queue. With core size h, choose W_L=2N_L−1 and W_R=2N_R+h−2. The old right predicate is precisely the right feedback inequality with that width, since position i is right distance h−1−i. The widths and h sum exactly to 57. The old centered pass is included (h=1).

The following analytic embedding covers every problematic tree, not just the subsets that genuinely meet the old right criterion. We use U_13=24, U_14=26 and U_15=28 as established rootless capacities. The first, third and fourth table lines have no unused vertex. Their tree is p→...→v at depth i; B has its root pointing to v; and p has twelve inleaves and one outleaf. When (b,i)=(14,1), the one extra leaf is either an additional outleaf of p, or an inleaf or outleaf of v. It cannot be an inleaf at p because inward excess is zero.

## General seating for a selected maximum-score v

Work in a tournament of order Q=57, except for one specified terminal-sink deletion below when Q=56. Choose a vertex v of maximum indegree m; thus m≥28. Write S=N⁻(v), X=N⁺(v), x=|X|=Q−1−m, and C=U_b+i. For p∈S let q(p)=|N⁻(p)∩X| and o(p)=d⁺_S(p). Then

    d⁻(p)=q(p)+m−1−o(p), and o(p)≥q(p)−1.

The last inequality follows from d⁻(p)≤m. Each of the i−1 intermediate nodes can be chosen among p's successors in S. Choose them first; any tournament on them has a directed Hamiltonian path (a maximum-forward order gives one), preceded by p and followed by v. Every S vertex points to v. Allocate the required p-leaves disjointly from these nodes and p itself, then embed B in any U_b remaining vertices of S. In addition to branch seat reservation, the initial occupation in S is i (p and the intermediate nodes); below, an explicit bound on the residual S consumption supplies the needed U_b places. The marked attachment root of B automatically points to v.

### Middle maximum score C<m<C+12

Set k=C+12−m, so 1≤k≤11. We show there is a p∈S with q(p)≥k, d⁻(p)≥12, and o(p)≥i−1. From the indegrees in X and d⁻(v)=m,

    sum_{p∈S} q(p) = e(X,S) ≥ choose(x+1,2).

Indeed, indegrees in X account for choose(x,2) internal arcs and x arcs from v; the remaining arrows received from S are at most mx−choose(x+1,2). Now assume all p fail the three-way test. Unless o(p)≤i−2, a row with q(p)≥k must have d⁻(p)≤11, giving q(p)≤11−d⁻_S(p). Thus its contribution is bounded by (k−1)+max(0,12−k−d⁻_S(p)); this bound also covers q(p)≤k−1. The sum of the maximum terms is at most choose(13−k,2): sum the deficit on the t contributing vertices and use their choose(t,2) internal arcs, then maximize over t. At most max(0,2i−3) vertices can have o(p)≤i−2 (average outdegree within that set). Such rows have q(p)≤i−1 and can add at most max(0,i−k) beyond the (k−1) baseline. Consequently the contradictory upper bound is

    m(k−1)+choose(13−k,2)+max(0,2i−3)max(0,i−k).

The attached integer check subtracts this expression from choose(x+1,2). It is positive in every one of the eleven m rows for each mode. Minimum gaps for (Q,i,C)=(57,3,27), (57,2,28), (57,1,29), (57,1,27), and (56,1,27) are respectively 89, 62, 34, 89 and 67.

For the ordinary one-p-outleaf shape use min(q(p),12) incoming leaves in X and the remainder in S. If q(p)<x, use a p-outleaf in X and at most m−C seats for the p-inleaves in S; no intermediate node is a predecessor of p. If q(p)=x, X has at least sixteen vertices throughout these middle ranges and provides all twelve p-inleaves. Now o(p)≥x−1 gives enough S p-successors for the path intermediates and one additional p-outleaf. The one extra S position is affordable as m≥C+1.

### Large maximum score m≥C+12

Pick p∈S with d⁻_S(p)≥12 and d⁺_S(p)≥i−1+r, where r is the number of p-outleaves (one ordinarily, two in the extra p-outleaf case). Such p exists: at most 23 vertices fail the first condition and at most 2(i−1+r)−1 fail the second, by averaging over each failing set; their sum is smaller than m. If m≥C+12+r, place all p-leaves in S. Otherwise at most r missing seats can be saved by using any C+12+r−m distinct vertices of X as p-leaves, with each used in its actual sign relative to p. This does not exceed either fan quota, as both the twelve-in quota and the r-out quota are at least r. In these threshold rows X has far more than the needed one or two candidates. If a separate v-outleaf is required from X, reserve it first. In the only saving row for that case, m=39, x=17, so this reservation raises no issue. The case X empty with that requirement is the deleted-sink mode below.

## Two boundary maxima and the regular trim

- For (b,i)=(14,2), when m=C=28 and Q=57 the working tournament is regular; x=28. A p with q(p)=x has d⁻_S(p)=0, so there is at most one such row. If no p has 12≤q(p)<x then 406≤sum q(p)≤28+27·11, impossible. For the selected p, use twelve p-inleaves and one p-outleaf in X; the path and B use S by C=m and o(p)≥q(p)−1.
- For (b,i)=(15,1), consider m=C=29 and x=27. If no p has 12≤q(p)<27, the set E={p∈S:q(p)=27} has at least four vertices because 378≤sum q≤29·11+16|E|, and at most five since their S indegrees are at most two. Choose v'∈E of indegree exactly two in E, which exists by the internal average and its two-cap. Its total indegree is 29, and its predecessor set S' consists exactly of old X and two E vertices. At least one old E vertex outside S'∪{v'} receives from every old X vertex. Thus none of old X can have all 27 outside vertices pointing into it in the new split. Only the two old E predecessors could be full, contradicting 378≤sum q'≤2·27+27·11 if the new split again lacks a row with 12≤q'<27. Use such a row and seat all p-leaves in the new outside set; C=m again. This reselects another maximum indegree vertex, so the score argument continues to apply.
- For (b,i)=(15,1) when m=28, the host57 is regular. Select any p∈S. Trim an original nonroot leaf of B15 (a tree has at least two original leaves) and put the connected B14 in S∖{p}, with 27≥26 seats. Its original parent remains and each host vertex has 28 neighbors of either sign. Thus reattach the leaf while avoiding p, v and all other already used branch vertices (at most 15 forbidden possibilities for that parent). The original root remains in S. At least 28−15≥12 eligible predecessors of p and at least 28−15−1≥1 successors remain, because v is a successor and the twelve predecessors do not consume a successor. Seat the hub leaves last.

## The three possibilities for the single spare leaf at (14,1)

- **Incoming at v:** use the (14,2) placement. Its intermediate w lies in S, and so does p. Both point to v. Keep the additional required direct p→v (automatic in S), use w as the inleaf of v, and ignore p→w. Extra arcs of the host are harmless.
- **Outgoing at p:** use i=1, r=2 and C=27 at Q=57. In the middle score range if X contains two p-successors, put both there and apply the ordinary incoming split. If it contains at most one, q≥x−1≥17, so put all twelve p-inleaves in X and at most two p-outleaves in S, where o(p)≥q−1 gives enough and C+2≤m for m≥29. At m=28 select a row with 11≤q<x: there is at most one full q=x row in the regular host and 406>28+27·10. This guarantees at most one extra S position, while m=C+1. The large-score argument already allows r=2.
- **Outgoing at v:** if m≤55, X is nonempty and an extra leaf of v can be placed there. In the middle range, if X has at least two p-successors, reserve one of them for v and one for the p-outleaf; p's inleaves keep the old quota. With exactly one outside p-successor, reserve it for v and put the p-outleaf inside S; all twelve p-inleaves fit in outside q=x−1≥17. If there are none, reserve any outside vertex for v, put the p-outleaf in S, and still have x−1≥17 outside inleaves. In the last two subcases C+1≤m and o(p)≥q−1 permits that in-S choice. The large-score argument uses an independent reserve in X as above. If m=56, v is a terminal sink; remove it and fix it as the extra v-outleaf, then reselect a maximum indegree v in the working order56 tournament. Every candidate v in this working set points to the removed vertex. The ordinary middle score proof still has positive margin by the Q=56 row, and there is no m=C boundary because the new maximum is ≥28>C=27. The ordinary large-score argument applies with the reserved sink already outside the working set.

This completes all four left exception pairs at actual host57; all branch orientations and rootings are admitted. No sweep over host tournaments or over B15 shapes was used.

## Existing host57 non-direct sources and positive side

The inspected [order-30 bundle](https://github.com/derekblair/math-proofs/tree/df0d52316b21e4a35051826a6a4a6e16d6a5acd5/research/sumner-deficit18-n30-complete) uses actual D=12,H=57 in the two grouped drivers, checking both lanes for each verified common split. Git blobs: generator d81ab66b2d1cd84bfbd47217526373bd6442e259; group-scout 87a025f19e240733cc9d99443ca66081eb8724e2; group-7 a53ac939a12b549a3f75e14fccfa04160ee5ab47; literal57 356cab0b301c76653d2a765e926304d41f1e54fa; literal reference 8a902064a3fd03a84b406791a690a2261ec398b1. Group checks account for 93,110,487 of the 93,114,621 old right-test misses (216,939 groups, 4,129,877 comparisons); the 33 expanded profiles give 4,134 literals checked at actual host57 (3,184,163 comparisons, zero unresolved). Source inspection confirms they use actual signed core feedback and the h+L+R=57 constraint. The large routines were not cold-rerun during this audit.

The separate [order-30 positive proof](https://github.com/derekblair/math-proofs/tree/f603b7546adea4096a1c41bbcfc79f87e10554f5/research/sumner-deficit18-n30-positive-orbits/) invokes the independent same-order D17 theorem only to create D compatible p-predecessors. Its standard branch queue was independently recounted here: 900 positive size lists; exactly six modes (13,[14]), (14,[15]), (15,[15,2]), (15,[16]), (16,[16,2]), (16,[17]) need its written/exact protected repairs. This addendum does not re-prove that separate positive argument or rerun its score-hull enumeration. The positive proof uses D17's explicitly two-sided order30 route, not a lower D18 claim.

## Replay

Run `sha256sum -c SOURCE.sha256 && node direct-overflows.js` to audit the integer score inequalities and the independent explicit allocation checks. The latter exhaust all quantified (m,q,o) rows in the written construction and try the exact number of incoming and outgoing hub-leaf assignments in X, with any required extra v-leaf disjoint. These are arithmetic controls for the written graph proof, not a host census or Lean verification. The newly verified result is the order30 zero-inward direct-wrapper repair, with the named actual-host adaptive dependencies. No result at n≤29.
