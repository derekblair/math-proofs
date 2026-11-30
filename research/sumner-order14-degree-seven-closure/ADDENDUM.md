# Degree-seven Sumner extension: both pure four-star residuals

Let (T) be an oriented tree on 14 vertices, with a chosen outgoing leaf (x) of (p). Assume (T-x) is 24-unavoidable and (p) has exactly seven in-neighbors in (T-x). Let (s) count vertices in components of (T-p) whose attaching arc leaves (p). Then (T) is 26-unavoidable in all the cases in BASE.md, and additionally:

- all (s=5), including a pure in- or out-star of order four and the singleton (x);
- (s=6) when the outward forest consists of (x), another singleton, and a pure in- or out-star of order four.

The conclusions also hold with every arrow reversed. These conditions cover 1,634 of the 1,705 degree-seven shape classes up to orientation-preserving isomorphism and global reversal. The 71 remaining classes all have (s=6), with (x) and one order-five branch which is not a non-antidirected path. The count is conditional scope, not a universal order-14 theorem or a claim of no overlap with other published results. The selected order-13 core hypothesis is not replaced by the unverified Mat manuscript. The proof is written plus an exact finite replay, not Lean.

## Host setup

In any hypothetical (T)-free host (G) of order 26, put (B=\{v:d_G^+(v)\le5\}), (b=|B|), and (X=G-B). By BASE.md, (7\le b\le11), every vertex of (B) has at least three successors in (B) and at least 14 predecessors in (X), and at most (E_b=5b-b(b-1)/2) arcs leave (B) for (X).

## Four explicit rooted-star placements

Suppose the chosen image (v) of (p) has at least three successors (S\subseteq B). Reserve any already placed outside leaves; in the placements using (X), ensure each selected (B)-center has at least three available predecessors in (X) (in particular exclude (v) if it is outside). A pure star of order four with its specified branch root a successor of (v) is constructed as follows.

1. Out-star, root=center: select (c\in S), then any three (B)-successors of (c). They omit (v) since (v\to c).
2. In-star, root=center: select (c\in S), then any three available (X)-predecessors of (c).
3. Out-star, root=leaf: choose an arc (c\to r) in (S). Use (r) as branch root and two further (B)-successors of (c) as leaves. None is (v).
4. In-star, root=leaf: choose (r\in S), take any (B)-successor (c) of (r) as center, and take two available (X)-predecessors of (c) as other leaves. Since (v\to r), (c\ne v).

No other cross-arcs are required for a subgraph embedding. The four star vertices need not all be successors of (v).

## Complete s=5

The original five-vertex outward forest proof handles every shape except a pure order-four star plus (x). For that shape, if some (v\in B) has outdegree five, use it as (p), apply the placement above, then put (x) in a still unused one of its five successors. The inward forest is an edge and six singletons. Even after excluding all five outward vertices, at least (14-5=9\ge8) of (v)'s predecessors in (X) remain.

Otherwise all of (B) has total outdegree at most four, so the existing (s=5) fallback gives an outside parent with at least eight predecessors in (X) and six successors in (B). An arbitrary order-four oriented tree fits inside those six by the small bound in BASE.md; after that (x) also fits. This uses disjoint incoming and outgoing sides.

## Pure order-four s=6

There are at least (m-13) vertices of indegree at least seven inside (X), where (m=|X|=26-b): those of smaller indegree form a subtournament of order at most 13 by its average indegree. A tournament has at most one sink; discard it if needed, leaving (m-14\ge1) candidates. Some candidate is missed by at most (\lfloor E_b/(m-14)\rfloor) members of (B). Thus for (b=7,8,9,10,11) there are respectively at least (5,5,6,8,11) (B)-successors of the chosen outside parent (v). Choose seven distinct predecessors and one successor of (v) within (X) to seat all inward leaves and (x). Each (B)-center in the four placements has at least (14-9=5) predecessors in (X) after excluding these eight assigned vertices and (v). Place the star and then use any unused (B)-successor of (v) for the second outward singleton, which is possible since the star used at most four of at least five such successors.

## Counting and replay

Any eligible center has undirected degree at least eight and is unique: each such center uses at least seven of the total degree excess \sum_u(\deg(u)-1)=12. Specifying one outward singleton is immaterial because they are permutable. Global reversal cannot leave an equivalent eligible seven-in orientation at the same center: the outward degree is (s\le6). Ordered slot attachment signs distinguish whether an arc points toward or away from the parent. A pure four-star has four rooted types (center or a leaf, for each direction). At (s=5) the inward edge has two root-oriented types, giving eight; at (s=6) all seven inward components are singletons, giving four. The independently instrumented canonical tree enumeration reports both disjoint splits and verifies all original counts and the new arithmetic. Run `node check.js`; `REPLAY.log` is that exact command's fresh Node 24.22.3 output. The exhaustive seven-host test is only the finite test in BASE.md, not a general host census.
