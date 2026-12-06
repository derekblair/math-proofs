# Order 43 continuation

Assume the graph and no-C4/no-C8 hypotheses of PROOF.md, now n=43.
There is a W-edge because the radius-2 union estimates give at least 15
vertices in W and cut at most 36 (adjacent hubs have at least 20 in W
and cut at most 28). The defect for any W root is 3+t <= 6. In particular
a1=b2=0, a2<=1, and b3<=1. If a2=1, all remaining defects vanish and t=3.
If b3=1 then a2=0 and the remaining defect equals t−1.

If some W root has t=0, root there, so all three first neighbors are W.
Such a root has a2=b3=0. Use n43-t0.cpp, the order-45 generator restricted
to t=0 and enlarged defect. A C6 through any first neighbor x with t(x)=0
would force b3(x)>=1 and consume at least four of its three defect units,
so such rows can be dropped. A weaker check on neighbors with t>0 causes
no loss of coverage.

Otherwise all W roots have t>0; choose an edge xy in W, anchor y as branch
0. Every first neighbor either is not W or has t>0. Its distances to hubs
up to three are already known in the base, exactly as at n45. In this
case all graph branches may apply extra necessary tests for embedded
cycles length5 and length6 rooted at a first neighbor in W. Every C5
uses an a2 horizontal, and there can be at most one such cycle. For its
two arms from the root, both after two steps are necessarily depth2:
a1=b2=0 and each arm simple. The unique horizontal a2 connects those
endpoints and uniquely determines the two arms. Every C6 instead
corresponds to a b3 merge: reaching a common endpoint in layer2 would
require two distinct horizontal edges there, impossible; layer1 is
impossible by unique parents. Each arm to a layer3 endpoint follows a
unique depth2 parent chain, and b3<=1 permits at most one unordered
pair. Thus c5,c6 for cycles actually already present in the base give
a necessary check 6*c5+4*c6<=3+t. This is all the short-cycle pruning.

Regular inputs (a2=b3=0): use n43-regular.cpp. Both depth3 hubs lie
outside branch0. Every first neighbor's branch is (1) a near hub's
own branch, (2) joined via an L3 horizontal directly to a near hub,
or (3) the first branch of an x-to-rim-hub geodesic. For (3) all
those geodesics share a first branch (otherwise create a C8).
Consequently at least one horizontal is necessary (there are only
two hubs), and the union of branches touched by (1),(2) plus the
number of rim hubs must have cardinal budget at least three. This
is the mask pruning. Ordinary same-cone rim folds as at n45.
The canonical action fixes branch0 and may swap branches1,2.

Irregular inputs: use n43-irregular-canon.cpp. The L2 horizontal, if
present, joins either siblings or two different first branches; each
can involve branch0 or not. The four representative L2 pairs are
(4,5),(6,7),(4,6),(6,8), since internal vertices of each branch can be
swapped independently and the two unanchored branches can be swapped.
In the sole L3 fold case the two L2 parents belong to different first
branches (same-branch distinct parents create C4); hence representative
pairs (4,6),(6,8). The first tentative L3 child of each selected parent
can be chosen as its merged child without loss. No rim fold can use this
mixed L3 child: choose a prefix to it in the other first branch than
the other parent, yielding a simple C8 through the rim fold. All other
rim folds are restricted to a single first branch and distinct L2 parents,
as before. In particular no triple rim merge is valid (each single
branch has only two L2 labels, and none can use the mixed L3 child).
When a2=1 no additional folds/horizontals after L2 are allowed.
The source does not use any shortcut assuming the hubs nonadjacent.

Local edge exclusion, rim degree and distance logic exactly as in the
order-45 replay; only the base topology enumeration changes.

## Final exact irregular replay

The final irregular source is n43-irregular-canon.cpp, split into shard 0
(all four L2 horizon classes), 1 (L3 parent pair 4,6), 2 (L3 parent pair
6,8). It makes two further safe optimizations. It tests prospective
subtree automorphisms by checking permutation bijectivity, every concrete
base adjacency, the distinguished x,y, and each already assigned near
hub. Only then does it generate the resulting finite group orbit on
ordered (degree-four,degree-five) hub placements and use its least pair.
This does not rely on purely recursive shapes certifying a DAG symmetry.
It also precomputes each pair of extra rim edges whose addition to the
base already completes an explicit simple C4 or C8. As soon as the
first is used, the other is unavailable, independently of any other
added edges. Neither refinement changes the feasible completion set
(up to marked-base isomorphism in the first). The exact final receipts
are the five complete output digests listed in EXPECTED-SHA256. Every file's final
line is a completed enumeration and zero leaves, not a timeout count.
