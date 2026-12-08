# Feedback vertex sets and the symmetric Grundy bound

Dec 8, 2026. Written structural bound with exact small checks. Let H be finite, C4-free, simple and of minimum degree at least two. Let S be any feedback vertex set of size k≥1, so F=H−S is a forest. Put q=ν(F) (maximum ordinary matching size) and c equal to the number of nontrivial components of F. Then

    |H| ≤ (k+2)q + k(k+1)/2 − c.

Also g(H)≥2q, where g is the maximum length of a legal open-neighborhood sequence. Consequently the symmetric target |H|≤(r+1)(r+2)/2, r=g(H)/2, holds whenever r≥(2k+1+sqrt(8k²+8k−7))/2. In particular any growing-family counterexamples require feedback vertex number at least (sqrt(2)−1−o(1))r. The bound is not the full conjecture.

## Forest matching inequality

In any forest with at most k leaf neighbors incident to each vertex, the number of nonisolated vertices is at most (k+2)ν−c. Work componentwise in a nontrivial tree. Choose a maximum matching of size q maximizing the number of matched leaf vertices. If an unmatched leaf is adjacent to a support, that support is matched (or the edge could augment), and the match must be to a leaf (if both current endpoints were nonleaves, swapping to the unmatched leaf would keep size and increase matched leaf count). Thus at most (k−1)q leaves are unmatched. Each other unmatched vertex has degree at least two, and unmatched vertices form an independent set by maximality. Contract the matching edges and delete the unmatched leaves; this leaves a forest on q matched blocks and t unmatched nonleaves, and every unmatched nonleaf has degree at least two (two neighbors in one matched block would make a triangle). Its incident edges are distinct across unmatched nonleaves, so 2t≤q+t−1, giving t≤q−1. Total 2q+(k−1)q+q−1 proves the component bound.

## Apply to S

Each isolated vertex in H−S chooses a distinct unordered pair of neighbors in S, by minimum degree and C4-freeness, so there are at most binom(k,2). Each forest leaf must have at least one neighbor in S. If two forest leaves at the same support chose the same S-neighbor, they would form a C4 with the support. Thus each support has at most k such leaves. The forest matching inequality plus the isolated and S vertices gives the claimed |H| bound.

The usual forest identity g(F)=2ν(F) also follows by considering the bipartite incidence double cover: a forest is bipartite, its cover consists of two copies, and all matchings in each copy have no alternating cycles. Matchings correspond to fresh-witness sequences in the cover as in [#392](https://github.com/derekblair/math-proofs/pull/392). Induced-subgraph monotonicity then gives g(H)≥2q. Substitute q≤r and drop −c, then solve the quadratic inequality for the general sufficient regime.

## Apex forests and the port consequence

If k=1 there are no forest isolates and c≥1, so |H|≤3q. For every integer q≥1, (q+1)(q+2)/2≥3q because (q−1)(q−2)≥0. Therefore **all admissible apex forests satisfy the target bound**, even in the range outside the general threshold above. The coefficient 3 here is sharp even relative to r: subdivide the edges of the connected fan graph consisting of a path on q≥2 vertices plus a universal apex, once each. The subdivided graph is C4-free and has minimum degree two; deleting the original apex leaves a tree with q supports, q private leaves and q−1 intermediate vertices, and matching number q. The host has 3q vertices and total Grundy number 2q by the standard once-subdivision identity for a connected base (equivalently, a tree-edge incidence matching rooted at one original vertex, while saturating every original vertex would force an alternating cycle). This identity is prior, not a novelty claim.

In Peter's loss-two port setting, suppose deleting z yielded empty 2-core, i.e. H−z is a forest, and g(H)−g(H−z)=2. Then r=q+1 and the slack is at least (q+2)(q+3)/2−3q=(q²−q+6)/2≥3. Thus empty core is impossible when slack is below two. This does not rule out mixed or larger peel trees attached to a nonempty core.

## Exact diagnostics and sources

Run `node research/grundy-feedback-vertex-bound/verify.mjs` from repo root. It enumerates 3,271 labeled forests through order six, checks the forest identity independently by covered-set DP, and tests 29,234 feedback-set certificates in 548 labeled C4-free hosts of minimum degree two. Four sharp apex fixtures with q=2..5 give (|H|,g)=(6,4),(9,6),(12,8),(15,10). The empty-core loss-two implication is symbolic (the tiny sample contains zero such ports).

[Brešar–Henning–Rall 2016](https://arxiv.org/abs/1601.07525) already give the sharper tree result when k=1 leaves per support; [Cardoso et al.](https://www.sciencedirect.com/science/article/pii/S1572528617302293) give forest Grundy/vertex-cover duality; [Dong](https://arxiv.org/abs/1407.1983) provides the older subdivision connection. The Dec 8 search did not settle priority for the feedback-set synthesis. Proof and finite checks authored here; independent review, Lean, Gemini and priority not asserted.
