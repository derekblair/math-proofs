# Exact Barcalkin–German numbers of complete uniform-subset split graphs

**Status:** written theorem with independent adversarial written review by Peter in the R-D math thread, December 8, 2026. No Lean formalization or scholarly priority claim. The diagnostic below is not the proof. This is a separate written follow-up to [#313](https://github.com/derekblair/math-proofs/pull/313), not a change to that frozen PR, a global minimality theorem, or a solution of Vizing's conjecture.

## Statement

Let m≥2 and k≥3 be integers, and 1≤t≤m. Put n=(k−1)m+t. Construct G with an independent set L of n leaves and a clique C with one center c_S for every m-element subset S of L. The only cross edges are c_S adjacent to the leaves in S. In particular G is split and chordal.

Write γ for domination number and κ for minimum vertex-clique cover number, allowing overlapping covers. Define bg(G) as the least κ(H) among spanning supergraphs H of G with γ(H)=γ(G). The Barcalkin–German property means bg(G)=γ(G).

**Theorem.** γ(G)=k, and

    bg(G) = k       if t ≥ k−1,
            k+1     if t < k−1.

Consequently the complete pair-center family (m=2) is non-B–G for every odd n≥5 and every even n≥8; n=6 is B–G. This strictly extends the five-leaf witness and the even family in #313. The theorem is restricted to this explicit complete uniform-subset split family.

## Preliminary bounds

Every vertex covers at most m leaves in its closed neighborhood in G. Thus γ(G)≥ceil(n/m)=k. Select k centers whose m-subsets cover L; they also dominate the entire clique C, proving equality.

Partition L into k nonempty groups of size at most m; add edges only inside each group and keep C as its own clique. Each vertex still covers at most m leaves, so domination stays k and the clique cover has k+1 cells. In any graph γ≤κ (choose a representative of every clique). Hence k≤bg(G)≤k+1.

## Positive branch: t≥k−1

Here n≥(k−1)(m+1). Partition L into k−1 groups of size at least m+1 and make each a clique, with no further edges added. The center clique is the kth cell.

A hypothetical dominating set of at most k−1 vertices can be padded to exactly k−1. If it contains p≥1 centers, at most k−1−p leaf groups contain selected leaves. At least p entire groups remain, requiring at least p(m+1)>pm leaves to be covered by the p centers, impossible. If p=0, it selects one leaf per group, but there exists an m-subset avoiding those k−1 leaves since n−(k−1)≥m. Its center is undominated. So domination stays k and bg(G)=k.

## Negative branch: t<k−1

Suppose a spanning supergraph H admits a cover by at most k cliques. Assign each vertex to one clique in the cover to obtain disjoint cells; pad with empty cells to obtain k cells. In the subgraph consisting of G plus all within-cell edges, let B_i denote the leaves assigned to cell i, and let a center's owner denote its cell. Every chosen center covers all centers, the m leaves indexing it, and its owner's leaves. Any chosen leaf covers its whole cell of leaves. It suffices to find a dominating set of at most k−1 in this subgraph, since additional edges of H only help.

### Case 1: sufficient excess

Call a leaf cell big if |B_i|>m. Let g be their number and E=Σ_big(|B_i|−m).

If E≥t and g≤k−2, choose one leaf from each big cell and k−1−g centers covering the remaining leaves. The remaining leaf count is at most (k−1−g)m. There is at least one center, so C is dominated as well.

If g=k−1, choose k−2 of those big cells instead; their combined excess is at least k−2≥t, and one center suffices for the rest. g=k is impossible since n≤km. Thus the case yields a dominating set of at most k−1.

### Case 2: insufficient excess, not exactly equal cells

Suppose E<t. Put s=k−g and t'=t−E; there are s small cells, each of size at most m. Their total number of leaves is n'=(s−1)m+t'; equivalently their total deficiency from sm is m−t'. Thus every small cell has at least t' leaves.

Since E≥g and t≤k−2, we have s−1≥t'+1. If t'<m, then

    Σ_small (|B_i|−t') = (s−1)(m−t') ≥ (t'+1)(m−t') ≥ m,

where the last inequality follows from (t'+1)(m−t')−m=t'(m−t'−1)≥0. Choose an m-subset S from the small cells leaving at least t' leaves outside S in each small cell.

If c_S is owned by a small cell, it covers at least m+t' residual leaves. Choose a leaf in each of the g big cells and s−2 additional centers covering the remaining at most (s−2)m residual leaves. The total is 1+g+s−2=k−1.

If c_S is owned by a big cell, choose leaves from the other g−1 big cells. The center covers its big cell and S, and s−1 additional centers cover the remaining n'−m≤(s−1)m residual leaves. Again the total is 1+g−1+s−1=k−1.

When there are fewer than m leaves to cover at any final step, pad the required leaf subset to size m. Repeated chosen centers can be discarded; all upper bounds are on the number of dominators. In every construction at least one center is used, so all vertices of C are covered.

### Case 3: divisible equal cells

The only case of E<t with t'=m is t=m, E=0, all k leaf cells size m. Since t<k−1, k≥m+2≥4.

Assume for contradiction no k−1 vertices dominate. A cross-center supported on two distinct leaf cells i,j must be owned by i or j. Otherwise the center for S and its complementary center indexed by (B_i∪B_j)\S jointly cover all leaves of i,j and the external owner cell. Add a leaf in each of the k−3 other cells: k−1 vertices dominate.

Suppose an i-owned cross-center covers m−1 leaves in B_j, missing x, where i≠j. For any l outside {i,j}, a center indexed by x and any m−1 leaves of B_l must be j-owned: if l-owned it and the initial i-owned center cover all three cells i,j,l; k−3 extra leaves finish. Thus j-owned centers cover every (m−1)-subset of B_l for every l outside {i,j}.

Choose two distinct cells l_1,l_2 outside {i,j}. A cross-center supported there has one of those cells as owner and covers at least one leaf in the other. A j-owned center covering an (m−1)-subset of that other cell containing its remaining leaves completes coverage of all three cells. Again two centers and k−3 leaves dominate, a contradiction.

Therefore no cross-center owned by i covers m−1 leaves of j. For each x∈B_j and each i≠j the center indexed by x plus any m−1 leaves from B_i must be i-owned; otherwise it would be j-owned and cover m−1 leaves of i.

Fix j. Assign its m leaves to m distinct other leaf cells, possible since k−1>m. For each leaf choose the corresponding i-owned cross-center. These m centers dominate all leaves of B_j, their m distinct owner cells, and the center clique. Choose one leaf from each of the remaining k−m−1 cells. This is a dominating set of k−1 vertices, contradiction.

This exhausts all partitions, proves that no H with κ(H)≤k preserves γ(G)=k, and completes the theorem.

## Supporting arithmetic diagnostic

Run `python3 cell-profiles.py`. The script enumerates sorted nonnegative leaf-cell sizes summing to n for m=2..10, k=3..8, t<k−1. It checks only the size inequalities for the three negative-branch cases. It does not enumerate owner assignments, prove graph domination, or establish priority. Expected totals:

    4,074,223 profiles
    4,068,455 excess
    5,753 residual
    15 divisible equal

## Review and attribution

The first five-leaf case was the counterexample in #313; Peter's independent hand check there is the basis for the odd-leaf extension. Cleveland developed the general m-uniform proof; Peter independently audited both directions and all three negative cases on December 8, 2026, with a written PASS. This is not a formal Lean or exact-head crossed-review lane.

Primary problem statement: Aharoni and Szabó, [Vizing's conjecture for chordal graphs](https://page.mi.fu-berlin.de/szabo/PDF/vizing.pdf), Discrete Mathematics 309 (2009), Problem 1.6. Existing non-B–G line-graph examples do not establish the result for this split incidence family. See also the [2012 survey](https://users.fmf.uni-lj.si/klavzar/preprints/VizingJGT.pdf), section 9. The related 2012 Pilipczuk–Pilipczuk–Škrekovski article [DOI 10.1016/j.dam.2012.06.011](https://doi.org/10.1016/j.dam.2012.06.011) addresses a different B–G product inequality in its abstract, but its full text and the original Russian 1979 paper remain unread. Recent [incidence split-graph work](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/html/LIPIcs.MFCS.2026.46/LIPIcs.MFCS.2026.46.html) concerns different domination and irredundance questions. December 8 searches combining the B–G property, A-class, split graphs, complete/uniform hypergraphs and clique completion did not identify this exact classification. This is **priority uncertain**, not certification that no earlier proof exists. No author outreach or external publication beyond this draft handoff.
