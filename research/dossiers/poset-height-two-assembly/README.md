# Finite co-height at most three and four outsiders of height at most two

**Status:** assembly of explicit written reductions and exact computations. Not Lean-verified and not a priority or human peer-review claim. Some component computations have written or scoped numerical review; this draft does not replace or merge the component drafts.

## Statements

1. Every finite nonchain poset of co-height at most three has a 1/3-balanced pair.
2. Every finite poset partitioned into a chain A and an induced four-element complement Q of height at most two has a 1/3-balanced pair.

Co-height is the number of elements outside a longest chain. A balanced pair has either ordering probability in [1/3,2/3] inclusive in a uniform linear extension. Claim 2 permits any designated chain A, not necessarily longest, and does not cover the four-outsider height-three or height-four complement families in general. No claim is made for the full conjecture.

## Complete case split

For the first statement choose a longest chain. If the complement is itself a chain, the union has width at most two and Linial’s theorem applies (see [Sah](https://arxiv.org/abs/1811.01500)). Every nonchain complement on at most three vertices is one of the antichains on two or three vertices, an edge plus an isolated vertex, or a V (or its dual). All are checked in this draft.

For the second statement, the comparability graph of a height-at-most-two poset is bipartite; isolated vertices can be assigned to either side. With four vertices its unordered graph is one of the seven rows below. Orientation is forced along each nontrivial connected component once its sides are chosen. Reversing the whole poset leaves the existence of balance invariant, and swapping the two components says that opposite orientations of disjoint edges do not give a new type.

| Four-outsider comparabilities | Exact evidence | Unresolved |
|---|---|---:|
| None | This draft, anti4, 50,786 | 0 |
| One edge + two isolated | [Pinned #349](https://github.com/derekblair/math-proofs/blob/d8f1993e2d3be2f1a314219b01df0457831a39f6/research/dossiers/poset-sparse-height2-complements/README.md), 3,944,214 | 0 |
| Two edges sharing a vertex + one isolated | [Pinned #349](https://github.com/derekblair/math-proofs/blob/d8f1993e2d3be2f1a314219b01df0457831a39f6/research/dossiers/poset-sparse-height2-complements/README.md), 10,259,056 | 0 |
| Two disjoint edges | [Pinned #346](https://github.com/derekblair/math-proofs/blob/a190f24b5751993bbd942202403220f30ac5ba46/research/dossiers/poset-disjoint-two-pairs/README.md), 34,051,800 | 0 |
| Three edges meeting in one vertex | [Pinned #347](https://github.com/derekblair/math-proofs/blob/c4ea4fca22bdef36a65aa7dd825dfcbfb75c02e4/research/dossiers/poset-star-complement/README.md), 6,638,868 | 0 |
| Three edges in a path, the N | [Pinned #348](https://github.com/derekblair/math-proofs/pull/348/commits/7915ecac1fb543719f8c52ce4e963b7715764d02), 313,271,379 | 0 |
| Four edges, K₂,₂ | [Pinned #348](https://github.com/derekblair/math-proofs/pull/348/commits/7915ecac1fb543719f8c52ce4e963b7715764d02), 227,925,720 | 0 |

This is a census of normalized instances in seven different types, not a claim about the number of unlabeled posets. No four-vertex height-at-most-two bipartite graph has five edges. With three edges and no triangle the graph is a tree, hence the star or path. This proves completeness of the table.

## Cutoffs for this draft

Denote each outsider’s A-gap interval [l,u], width L=u−l. The growth of the CDF through 1/3 and 2/3 is visible through A/outsider comparisons (the outside endpoints have sentinel masses zero/one). Without any balanced pair, a majority gap has point mass strictly larger than 1/3, with mass before it below 1/3 and mass through it above 2/3.

Choose a uniform original linear extension and condition on its deletion of an outsider. Its original position is uniform among insertion slots allowed in the deleted extension. Any nonpartner outsider creates at most one extra slot in a gap; compulsory neighbors already bound the corresponding end of the interval, so they cannot add slots. A majority gap t of an outsider with at most c slots per gap satisfies t−l≤2c−1 whenever the earliest feasible gap in every such fiber is l. Dually, u−t≤2c−1 when the latest feasible gap is u.

* **r independent outsiders (including r=2,3,4).** All L+1 gaps of any one outsider are possible in each fiber. Its max atom is at most r/(L+r), since there are at most r slots at the tested gap and at least L other slots. So L≤2r−1 without balance. Thus n=|A|≤r(2r−1) after universal deletion.
* **One edge q<z plus one isolate.** The isolate has L≤5 by the same argument with r=3. The edge partners each permit only one other outsider to add a slot: c=2. Hence t_q≤l_q+3 and t_z≥u_z−3. With probability >2/3 we have g_z≥t_z; on that measurable event in the q-deleted extension the feasible q range reaches at least u_q−3. At most five slots are through t_q and at least L_q−6 are later. If L_q≥11, early has conditional mass at most 1/2 on that event and unconditional mass below 2/3, contradiction. Duality gives both edge widths ≤10.
* **V with two leaves (or dual).** In the reflected orientation a minimal leaf z has only successor q and one unrelated outsider. Thus t_z≤l_z+3. The maximal hub q has both other outsiders as compulsory predecessors and only one slot per feasible gap, so t_q≥u_q−1. On g_q≥t_q (probability >2/3), z's feasible gap interval reaches u_z−1, with at most five slots through t_z and at least L_z−4 afterwards. L_z≥9 is impossible by the same averaging. Returning to the original orientation, l_z≥u_z−8≥u_q−8 for both leaves. The q-deleted extension always permits q through u_q−8 and q has one slot per gap; t_q≤l_q+1. If L_q≥10 then one late slot and at most two early slots are legal in every fiber, contradicting early mass >2/3. Hence hub width ≤9, leaves ≤8.

An A-element comparable to all outsiders is comparable to all elements. Every extension after deleting such an element has exactly one way to reinsert it, so all other pair probabilities are unchanged. After stripping these elements, each remaining A-element is incomparable to at least one outsider, and hence n≤ΣL. The three-outsider edge/V bounds both give n≤25; the maximal n used here is 28 for four antichain outsiders.

## Enumeration and independent formula controls

A tuple of outsider intervals with pairwise overlaps for incomparable pairs and monotone two endpoints for comparable pairs is sufficient to realize the requested poset. To see that adding the chain relations creates no new comparisons, any directed path using the chain and bracketed by outsiders forces u_i<l_j between those bracket outsiders. Additional comparable outsider steps preserve the endpoint order and can only extend such a strict gap separation. Thus a new incomparable pair would have disjoint intervals, which is excluded. All widths are nonnegative.

For the antichain and edge cases choose an isolated anchor, shifting its lower endpoint to zero. Every other interval overlaps it, so if the anchor upper endpoint is h and an outsider width is bounded by w, that interval is enumerated by −w≤l≤h and max(l,0)≤u≤l+w. Antichain names may be sorted by interval, keeping ties; the distinct edge pair imposes endpoint order and needs no swap. For the V the center has lower endpoint 0 after universal deletion, its upper endpoint h≤9, and the leaf intervals necessarily overlap and have smallest lower endpoint ≤h (otherwise a universally comparable separator remains). The first-starting leaf has width ≤8, so both starts are ≤h+8. Both upper endpoints are ≥h, and sorting the leaf types with ties retained preserves completeness. Before replay the code translates the minimum gap endpoint to zero and takes the maximal endpoint as n; a remaining suffix beyond the maximum would be universal.

The DP state is (a,S), with a chain elements already placed and S the placed outsiders. An outsider is available exactly at a legal gap, after all its Q-predecessors. Advancing along A requires placing all outsiders whose upper gap is at most a. These rules are precisely the partial-order restrictions, so complete paths are in bijection with extensions. Forward and backward counts give the number of paths through each placement edge by multiplication, and summing those edges gives exact ordering and gap marginals. All chosen comparison thresholds are inclusive in the 1/3 tests. A coarse extension bound is 24·29^4, below 18 million, so signed 64-bit arithmetic is safe. The DP was cross-checked by literal permutation-and-gap enumeration: 5,000 seeded profiles and 119,670 exact counts, including infeasible intervals and ties.

## Replay

    g++ -O3 -std=c++17 -Wall -Wextra -Werror small-census.cpp -o /tmp/small-census
    /tmp/small-census

Columns: type, profiles, balanced outsider-pair, balanced A/outsider pair, unresolved.

    anti2 34 14 20 0
    anti3 1091 894 197 0
    anti4 50786 49467 1319 0
    edge3 22121 9618 12503 0
    vee3 15246 4753 10493 0

Source SHA-256 72f1fed1d6bbb32d9d7d152bc282e7509ac48a1c5b439d2d1a1e365871cda17b; log SHA-256 5f7a0a1bc43f2801a86f53e3ae374ead2690a47ea09d8dc7b5029a426fca8c1a.

## Prior work and release scope

Known width-two results, the [Chan–Pak survey](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf), and [Aires–Kahn](https://arxiv.org/abs/2510.26134) are context. A recent work claims all [split and co-height ≤2 posets](https://mathematics.distributed.systems/problems/open-poset-one-third-two-thirds.html). A separate [Fathi working-paper package](https://zenodo.org/records/23933091) claims substantially broader conditions and may subsume substantial parts or all of statement 1; it is not used by these cutoffs or computations. Novelty is not established. The computation and even a compiled Lean artifact would be distinct from scholarly priority or human peer review. Larger co-height and the general conjecture remain open in this dossier.
