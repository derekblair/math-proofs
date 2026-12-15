# Folded matched rails with one index parity fixed

**Theorem.** Let two rails A and B each be a path on k vertices, numbered in the same order from outer to inner. Add matching rungs A_i—B_{p(i)}. Suppose p is nonidentity and is the identity on one index parity. Then there is a nonreference spanning two-path cover, with each path joining one outer end to one inner end.

Thus all permutations that move only one parity are covered, including arbitrary disjoint interleaving nontrivial cycles and no adjacent moved pair in the same cycle. This is a local folded-rail theorem, not unrestricted Sheehan and not the case where p moves both parities.

## Structural selection

Call the other parity (the potentially moved labels) the sites, and call the intervening fixed-parity labels the centers. Choose distinct sites x<y in the same nontrivial orbit with y−x minimum over pairs from all nontrivial orbits. Then no other site of this primary orbit lies in (x,y); any other nontrivial orbit has at most one site in (x,y). Indeed any pair in (x,y), or an interior same-primary-orbit site together with x, has smaller distance. Treat a fixed interior site as its own singleton orbit.

Follow the primary forward orbit from y until x, without repeating vertices. Select all the rungs of this directed orbit path: sites y,p(y),...,p^{-1}(x) on A. Do not select x's rung. Select the rungs of every site in every other orbit that meets (x,y), including the fixed sites there. Hence all interior sites are selected, all selected secondary orbits lie fully in the active set, and at the moved parity the image B active set differs from the A active set exactly by replacing y with x.

Finally select the fixed center rungs as follows:
- all centers strictly between x and y;
- the immediately-right center of each selected site strictly before x;
- the immediately-left center of each selected site strictly after y.

The categories are disjoint, and the exterior chosen centers exist even when the first or last site is a rail endpoint. For each selected exterior center delete its rail edge toward its associated selected site, on both rails. At each gap center delete toward the right site in A, and toward the left site in B. These deletions are matchings whose endpoints are exactly the two active sets: within the gap, A uses the sites from just after x through y, B uses the sites from x through just before y. Outside the gap both use identical selected sites. Thus the switched graph has degree one at the four endpoints and degree two elsewhere.

## Why the switched subgraph has no subtour and the required pairing

Let L,R be the numbers of selected sites on each side outside the gap, and d be the number of gap centers. There are t=L+d+R red cuts in each rail, with d≥1. Contract each retained red segment to a block A_j or B_j, in rail order j=0,...,t. Blocks 0 contain the outer ends, blocks t the inner ends. Red segments are disjoint paths (allowing singleton vertices). We keep distinct edge labels even when contraction creates parallel edges. Contraction neither changes how the endpoints are connected nor hides a cycle, because each contracted red segment is a tree and any internal block has only its two boundary rung ports.

The center rung at cut j joins:
- A_j to B_j when 1≤j≤L;
- A_(j−1) to B_j when L<j≤L+d;
- A_(j−1) to B_(j−1) when L+d<j≤t.

Exterior selected sites occupy corresponding blocks on both rails, indices 0,...,L−1 at the left and L+d+1,...,t at the right. The gap has A_y at block L+d and B_x at block L, but no selected rung port A_x or B_y. For each gap-interior site, at distance i in steps of two from x, its two selected rung ports are both at block index L+i (1≤i<d). These statements follow immediately from whether its deleted edge is left or right on each rail.

For the following argument add two **virtual cap edges**, A_0—B_0 and A_t—B_t. They connect the outer pair and the inner pair, respectively. Both are distinct because t≥1. Together with the fixed center rungs, they supply an aligned link A_j—B_j at each index j from 0 to L and from L+d to t; all other center rungs are the diagonals inside the gap.

We now exhibit a single circular traversal in this augmented block graph.

1. Start at B_x's block B_L, take its aligned link to A_L, and take the next diagonal to B_(L+1). For each gap-interior site v in order, the diagonal arrives at B_v. It leaves the gap via the odd/site rung traversed BACKWARD to A_{p^{-1}(v)}, then follows aligned exterior links A_u→B_u and backward site rungs around the rest of that orbit, returning at A_v. If v is fixed this is just the rung B_v—A_v. Because each secondary orbit meets the gap exactly once, no two of these detours meet, and every intermediate block on each detour is exterior and has its aligned link available. Continue via the next diagonal. After the last diagonal, use the aligned link B_(L+d)—A_(L+d) to reach A_y's block. This is a simple path from B_x to A_y. Its blocks are exactly both copies of each secondary site, the needed gap blocks, and the endpoints of this path, with no primary exterior site included.
2. From A_y, traverse the selected primary site rungs forward along y→p(y)→…→x, using the aligned exterior links B_u→A_u between successive primary site rungs. Every intermediate primary site lies outside the gap. This is a simple path from A_y to B_x, internally disjoint from step 1.

Their union is a single cycle. All blocks appear: every exterior block either one of the selected primary sites or secondary sites, and the only gap blocks are exactly the diagonal stripe's ends and interior detour entrances/exits. The cap at index 0 is present either on an exterior orbit route or at the very start of the gap path (L=0), and the cap at t likewise is either on an exterior route or at the end of the gap path (R=0). There is no missing endpoint link when there is just one exterior cut, or when a gap endpoint is already a rail endpoint.

Delete the two distinct cap edges from this one cycle. The resulting two paths each have one endpoint on each deleted edge, since they are the two arcs between those edges in the cyclic order. Hence each has one outer and one inner endpoint. Lift the block paths through their retained red segments to obtain a literal spanning two-cover. At least the rung at y is selected, so the cover differs from the all-rail reference.

## Fold and a further guard

Any odd reflection-symmetric two-rail graph whose folded permutation satisfies this theorem has an alternate preserving its original outer pairing, by the two-sheet lifting lemma in the neighboring centrosymmetric report. The fold may have arbitrary sheet twists: each usable folded path has one inner end, and its two lifts join through the fixed middle along that inner rail.

More generally, for a parity-preserving permutation moving both parities, fix either parity as sites and run the same minimum-gap selection on its site orbits. If all of the center indices chosen by the construction happen to be fixed by p, the proof is unchanged: it uses no unselected center rung. This is a sufficient guard, not an existence theorem for a guarded pair when both parities move.

## Independent construction replay

Run python replay-one-parity.py. It independently selects the same mask from literal orbit data and checks both forced matching deletions and all edge insertions on both rails, ruling out any cycle by union-find and requiring the two outer ends in distinct components. It does not assume the contracted description. The script tests all permutations of the moved-index parity for parity-class sizes 2..8, four rail length/parity layouts, random longer inputs, and a deliberately interleaved family of transpositions with no adjacent sites from the same orbit (one secondary detour per interior site). Exact replay outcome recorded separately. No end-to-end Lean claim.

Terminal replay: 184,900 nonidentity permutations across the four layouts (6,772 genuinely require at least one secondary detour), 17,930 random nonidentity fixtures, and 98 deliberately interleaved families. No misses; largest secondary count 98. GNU time 5.285 seconds, Python 3.14.8. The 21-vertex-per-rail order-one-hole obstruction also gets a usable mask of 18 rungs from this construction (other masks may be smaller).

The Lean fixtures check the exact path labels, adjacency, disjointness, spanning sets and end types for two concrete orders: a strict interior bond with a fixed gap, and two interleaved moving-parity transpositions requiring a secondary detour. The unbounded construction is a written argument, independently audited. No general two-parity, full Sheehan or priority claim.
