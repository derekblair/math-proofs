# Deficit 18, order 29: complete repair of the zero-inward direct-arm lane

We work at actual host order 55. The normalized order-29 tree has eleven p-inleaves, one distinguished actual p-outleaf, and sixteen residual outward vertices. This proof repairs exactly the omitted left check on the archived successful right-arm words. It uses the pinned B≤15 rootless capacities (2b−2 for 2≤b≤15 and one for a singleton), not sharp capacities for special larger shapes. The existing grouped/literal and positive-sector dependencies are distinguished below.

## Exhaustive possible overflow shapes

Consider an old successful p-first outward directed core. Let a remote inward component B of order b attach at a core vertex v of depth i≥1. The sixteen outward vertices outside the reserved p-outleaf contain its b vertices and all i path vertices after p disjointly, hence b+i≤16. Its sufficient left surcharge is U_b−b+ceil(i/2). The exact pairs with surcharge over eleven are:

| b | i | surcharge | residual spend 16−b−i |
|---:|---:|---:|---:|
|11|5|12|0|
|12|3|12|1|
|12|4|12|0|
|13|1|12|2|
|13|2|12|1|
|13|3|13|0|
|14|1|13|1|
|14|2|13|0|
|15|1|14|0|

If every job avoids these pairs, place remote jobs before the eleven p-inleaves. Before those leaves there are always at least eleven vertices of mass still unplaced, covering each remote surcharge. The left width is 2N_L−1; take right width 2N_R+h−2 for h core positions, right mass N_R≥1. At position i the right-distance exact conservative inequality is equivalent to the original right predicate 2P+2(U_b−b)−i≤2N_R. Summing both widths and h gives 55. The same formula includes the centered case h=1.

For an exception fix just the prefix p→...→v of length i and the remote B entering v. Any leftover vertex lies in a tree attached to that prefix: it cannot attach through B or any of the fixed p-leaves (that would enlarge the chosen component or cease to be an actual leaf). This classification is valid even if the original arm continued beyond v. With no spare spend the shape is exactly the indicated path, B, eleven p-inleaves and the reserved p-outleaf. With one spare it is a single signed leaf attached to p, v, or any internal path vertex, excluding inward at p. The three one-spare rows have respectively seven, five and three such placements. With two spares only (b,i)=(13,1) occurs; the possibilities are two singleton leaves in the three classes p-out, v-in, v-out (six multisets), or an order-two branch in one of these three classes with either root orientation (six cases). Together there are 32 attachment configurations in the chosen-arm description. They need not be 32 disjoint final orbit classes; coverage does not depend on such disjointness.

## General exact split and auxiliary core

Write r for the number of p-out positions including its reserve, z for additional v-in positions, and s0 for additional v-out positions. Either side may use two specified positions for one B2: any two respective compatible vertices have an arc and the branch root may occupy the appropriate endpoint in either orientation. In a non-B2 case they are simply individual leaves.

If an extra interior leaf occurs, we will embed the i−1 internal path vertices and that leaf all in p's successor set within the predecessor set of v. At i=2 this local tree has two vertices and needs two seats. At i=3 it has three vertices, is some orientation of a path, and needs at most four seats. This works regardless of the attached internal vertex and sign. Every chosen local vertex receives from p and points to v, so the first and last prescribed links hold. With no interior spare the internal vertices simply form a directed path on i−1 vertices. Write o0 for the guaranteed number of p-successor seats needed locally: 2 or 4 for an interior spare at i=2 or 3, and i−1 otherwise. Write j=1 for the one interior spare and j=0 otherwise. Thus the required working predecessor reservation, before seating p's leaves, is C=U_b+i+j+z, which includes p, the used local vertices, the z v-in positions and U_b for B. Treat the extra v-inleaf of B14 at depth 1 by instead using the B14 depth-two construction: its intermediate w and p are both in the predecessor set of v, so p→v and w→v hold and the assisted edge p→w may be ignored. This is an arc-preserving non-induced embedding, not an identification of vertices.

If s0>0, delete Z={u:d⁺ in the original host is less than s0} from the host. Its internal score average gives |Z|≤2s0−1. If s0=0 delete nothing. Choose a maximum indegree vertex v in the remaining working tournament, of order Q between 55−max(0,2s0−1) and 55. Let m=d⁻(v), S=N⁻(v), X=N⁺(v), x=Q−1−m, and s=min(s0,x). Reserve exactly s of the v-out seats in X, and the remaining s0−s in Z, possible because v has at least s0 original out-neighbors and exactly x in the working set. This includes sink and near-sink cases, even at Q=52, without using deleted vertices for any other component. No particular reserved v-out vertex is fixed before deciding the p allocations.

For p∈S define q=|N⁻(p)∩X| and o=d⁺_S(p). Its working indegree is q+m−1−o and is at most m, so o≥q−1. Let u count chosen p-inleaves in X and w count chosen p-out positions in X. The following direct integer system is sufficient:

    0≤u≤min(11,q),  0≤w≤min(r,x−q),  u+w+s≤x,
    11−u≤m−1−o,  o0+r−w≤o,
    C+11−u+r−w≤m.

Choose the p's exterior positions in X by sign, then the s unused v-out positions there. Inside S choose the p-in and p-out positions (disjoint by sign), and find the interior part in the remaining at least o0 p-successors in S. Only the actual used i−1+j vertices are consumed there, not all o0 potential seats. Choose any z free v-in positions in S, and place B in the ≥U_b vertices left after these choices. Its designated root points to v because all its seats lie in S. The unused local v-out positions in Z may be used with the X positions for a single rooted B2; they are all true successors of v. These sets are all disjoint from v and p as required. A directed path of any needed order exists on the given tournament positions by maximum-forward ordering. The sole local 3-vertex bound 4 is also elementary: the directed path always occurs, and choosing a vertex with two out-neighbors or two in-neighbors realizes either antidirected orientation, by score average in a 4-tournament.

## Finding a p meeting a verified row

Except for the small trim cases below, m≥C. At middle m>C and k=C+11−m>0, the cross bound is

    sum_{p∈S} q(p) = e(X,S) ≥ choose(x+1,2).

Indeed the total indegree in X counts its internal arcs and all x from v; subtracting the cap m per vertex proves this bound. We require q≥k, working indegree at least eleven, and o≥o0. If no such row exists, every row not failing o≥o0 with q≥k must have indegree at most ten, so it contributes at most (k−1)+max(0,11−k−d⁻_S(p)). The summed positive part is at most choose(12−k,2), by counting the internal arcs of the contributing set and maximizing over its size. At most max(0,2o0−1) vertices have o<o0 by average within that failing set; each has q≤o0 by the global cap, so the necessary bound on their total additional contribution is max(0,2o0−1)max(0,o0+1−k). Hence the following upper bound on the sum would hold:

    m(k−1)+choose(12−k,2)+max(0,2o0−1)max(0,o0+1−k).

When m−C<r we also impose q<x. In precisely the six rows where this guard is invoked the score arithmetic below verifies m≥x. Full-q rows satisfy d⁻_S≤m−x, so there are at most 2(m−x)+1 of them. Add (2(m−x)+1)(x−k+1) to the failure upper bound to allow all these rows. The included exact integer control shows strict gap in every middle row: at least 23 without the added restriction, and at least 13 in the additionally restricted rows. It also checks the displayed allocation system for **every** q and o satisfying those proven conditions, not a guessed row.

At large m≥C+11, take p with d⁻_S≥11 and o≥o0+r since at most 21 and max(0,2(o0+r)−1) vertices, respectively, fail those conditions and the sum is <m in every large row. The allocation system is then checked for every q and o satisfying these conditions and o≥q−1. Equivalently most such rows have enough seats entirely in S, and the few near the boundary can save p-leaf positions in X. The finite integer check avoids an informal assumption about the useful signs on X.

### Exact m=C boundaries

Here seek 11≤q≤x−(r+s), so all p-leaves and the s assigned v-out positions can be chosen in X. If m=27 (Q=54 or 55), let cap=x−(r+s). Rows with q>cap satisfy d⁻_S≤m−cap−1, so at most 2(m−cap−1)+1 such rows occur by induced score average. Otherwise, in the absence of any sought row, q≤10. The resulting cross upper bound

    10m + (2(m−cap−1)+1)(x−10)

is strictly below choose(x+1,2) in every m=27 boundary row; the tightest gap is 1 at Q=54. With q≥11, o≥q−1≥10 is sufficient for all local auxiliary path/leaf choices here.

For m=C=28, only Q=55 and r+s=1 occur. Then x=26. If there is no 11≤q<26, the cross lower bound 351 forces at least five full rows q=26, because 351≤280+16·(#full); at most five can occur, since their S indegrees are at most two. Exactly five therefore occur and form a regular five-vertex tournament of indegree two, with no other in-neighbor inside S. Pick v' from this five-set, thus at the same maximum indegree 28. Its new predecessor set is old X plus exactly two vertices of the five-set. At least one other vertex in that set is outside the new predecessor set and distinct from v'; every old X vertex points to it. Therefore none of old X can be full in the new split, and the at most two full rows would give 351≤280+2·16, impossible under an assumption of no sought row. Thus the replacement pivot works. No m=C=29 row is treated by this argument.

### Low maximum-score trims

These apply only in the original host55 (no v-out extra), with m=27,28,29 for B15 at depth one, or m=27 for B14 at depth two (including the redirected extra v-inleaf). At m=27 the full host is regular.

For the B14 case at m=27 choose any arc p→w inside S, giving the path via w and v. Trim one original nonroot leaf of B14, embed B13 in the 25 other S seats with U_13=24, and restore the leaf from its retained parent's appropriate neighbors in the full regular host, avoiding p,w,v and used branch images (fewer than 27 exclusions). The branch root stays in S. Since w and v are successors of p, at least 27−14≥11 unused predecessors and at least 27−14−2≥1 unused successors of p remain. Use these for its leaves.

For B15 choose p∈S of indegree at least 26. The total deficit from m is 55(m−27); fewer than m vertices can have indegree≤25 because each spends ≥m−25 deficit units (the bound is 0,18,27 at m=27,28,29). Reserve p and v but do not yet place p-leaves. At m=27 trim one original nonroot leaf; the 26 remaining S∖{p} seats suffice for B14. The parent has 27 neighbors of either sign; restore avoiding all used vertices.

At m=28 or 29, an order15 branch with at most three leaves fits directly inside S∖{p} by Dross–Havet's few-leaf bound at most 25, valid already with the usual ceiling. Otherwise trim t=2 or 3 original nonroot leaves, respectively, keeping every parent and the original root. The verified capacities of the trimmed branches are U_13=24 and U_12=22. Let E=m−1−U_{15−t}, equal to 3 and 6. Low vertices of indegree≤15 number K≤floor(55(m−27)/(m−15)), at most 4 and 7, respectively. Exclude the first min(E,K') lows in a median order of the low subset of S∖{p}, with K'≤K. The remaining reduced branch fits. Any retained low vertex at zero-based index j≥E has at least ceil(j/2) earlier compatible predecessors; at most j−E are retained, giving at least E−floor(j/2)≥t protected excluded predecessors by K≤2(E+1−t). For an inward leaf of a low parent, these protected places avoid all fixed images and at most t−1 prior repairs have used them. For a nonlow inward parent indegree≥16, the only potentially used predecessors are other branch images and p, not v (the parent lies in S and points to v); at most 15 can be used. Outward repair is safe since minimum outdegree is at least 25 and at most 15 initially prescribed witnesses plus p and v could be excluded. Greedy repairs preserve the root's original image. Afterwards at most 15 predecessors of p were used, leaving ≥26−15=11 p-inleaf places; at most 16 successors were used including v, leaving one p-outleaf place. This handles every original B15, with no claimed U_15≤27.

## Reproduction and dependency scope

Run `sha256sum -c SOURCE.sha256 && node direct-overflows.js`. The exact integer program generates all 32 attachment modes and checks all relevant working orders, maximum scores and compatible q,o rows. Checked counts: 335,962 allocation rows; 445 middle cases (minimum unrestricted gap 23), six additional full-q restrictions (minimum gap 13), 12 boundary rows of which two use the m28 reselection, five trim rows, and 809 large cases. This is not a census of host tournaments or a replacement for the written geometry.

The original [actual host55 group/literal suite](https://github.com/derekblair/math-proofs/tree/311c3b4e4e1f43dc55bf39b480feb9602fd8501e/research/sumner-deficit18-n29-complete) has been source-inspected, not cold-rerun here. The grouped modules use D=11,H=55, actual signed left and right deadlines and a common feasible exterior split in every legal ordered core. The 93,110,487 grouped words used 4,129,877 recorded model checks; exactly 4,134 expanded literal words used 3,184,163 checks (zero open), with the width marker and real root-index fixture. Key Git blobs: generator d81ab66b2d1cd84bfbd47217526373bd6442e259, group-scout fea414c4fb82a9818de5adb0e769684eff59cf3f, group-7 2bc7db29466233221a0d39eb6f10b6a86520bf7c, literal55 f4240dd456a84f89be3aa48f1afd9ee60f661f7e, literal reference 30a159903436e54e8cca4596f9ca6eae9a7ec11a. Together these cover precisely old right-direct misses. The repaired direct proofs above cover every old successful right word. This closes the complete zero-inward-excess lane of the specified D18 family at order 29. The [old positive inward proof](https://github.com/derekblair/math-proofs/tree/311c3b4e4e1f43dc55bf39b480feb9602fd8501e/research/sumner-deficit18-n29-positive-orbits) is logically separate; its ten high score modes were not independently re-replayed during this zero-side repair. No lower orders, full Sumner at order29, or end-to-end Lean theorem are claimed.
