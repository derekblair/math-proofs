# Closing three high-inward-excess bins of strict deficit thirteen

At every order n≥25, the 4,635,119 strict-deficit-13 classes in the three high-inward-excess bins left by the [pinned #219 baseline at 3e43501e](https://github.com/derekblair/math-proofs/tree/3e43501e28ce88f5531a2cdf9f5158aec204d184) all embed in every tournament on 2n−3 vertices. These classes are disjoint from its 31,830,181 certified classes, so the total is **36,465,300 of 38,316,397** qualifying classes at each stable order. The scope is exactly the three residual bins defined below, not the 1,851,097 remaining classes, a Lean proof, or unrestricted Sumner.

## Residual profile and reduction

Normalize the qualifying center so it has n−13 inward arcs and an outgoing singleton. At order 25 there are eleven excess vertices, of which e are spent on inward branch excess (order minus one) and 11−e on additional outgoing branches. The published exclusions are an inward two-vertex branch, an inward Hamiltonian-unavoidable path, and two inward nonsingletons using all excess at e=11. For the other branches, compare the already published centered surplus tests. The re-run exact residual counts by increasing e are:

| e | classes still uncovered by the pinned proof |
|---:|---:|
| 0 | 1,377,596 |
| 1 | 0 |
| 2 | 181,388 |
| 3 | 74,960 |
| 4 | 89,748 |
| 5 | 53,868 |
| 6 | 28,561 |
| 7 | 44,976 |
| 8 | 0 |
| 9 | 128,616 |
| 10 | 348,459 |
| 11 | 4,158,044 |
| Total | 6,486,216 |

Here is a structural reduction for e∈{9,10,11}. All additional outgoing profiles of spend at most two already fit: besides the reserved singleton, these are nothing, one singleton, or two singleton leaves / one order-two branch. The respectively 1, 1, 3 possibilities all have zero surplus because order-two rooted oriented branches each fit in two seats.

If q≥2 inward branches are nonsingletons, each spends at least two excess (the two-vertex case is excluded), so their maximum order is at most e+3−2q. There are 12−q inward singleton leaves. When e=11 the case q=2 was already excluded by the pinned proof. For every other combination with q≥2, even the original Ai–Lian surplus δ(b)=ceil((11b−23)/7) is bounded by 12−q, except possibly e=10,q=2,b=9 and e=11,q=3,b=8. In an exceptional profile, every other nonsingleton is of order three, with surplus at most one. The only potentially large-surplus job can therefore go first and its remaining order includes those small branches as well as the singletons. In every case the centered test is already passed.

Thus every class still uncovered in these bins has one inward branch of order b=e+1 (and eleven inward singleton leaves). The centered incoming side now just asks for this branch to be universally embeddable in b+11 seats, because its order plus surplus is its seat bound and all remaining jobs have zero surplus. Applying the published leaf-profile bounds shows that the surviving branch has 6–7 leaves at b=10, 6–8 at b=11, and 5–10 at b=12. For example at b=12 and total incoming order 23, Dross–Havet passes every leaf count ≤4, the star bounds pass 11, and both the general and the two leaf-count bounds exceed 23 at every intermediate count. \`population.py\` independently recomputes these leaf totals, the rooted orientation counts, and the full exact residual table.

It suffices to certify all **unrooted** orientations of the indicated branch skeletons in hosts b+11. When the branch is placed in correctly adjacent candidate vertices, its root can map to any of them, so the unrooted universality theorem proves every rooting. The old centered proof then places the whole outer tree in host 2n−3. Adding an inward singleton preserves the queue and costs exactly two host positions, as before. The center is unique at every order in this range and the balanced polarity tie is irrelevant to these branch shapes, so add/delete dominant singletons bijects the stable classes.

## Complete branch census and rooted weights

The C++ source builds rooted **unoriented** shapes by the canonical child-multiset recursion, then unroots them by computing all rooted encodings and taking their minimum. Thus it enumerates one skeleton of each type. The known totals 106, 235 and 551 for orders 10,11,12 provide a cross-check. For every eligible skeleton all 2^(b−1) arc orientations are enumerated and deduplicated by their actual minimum signed rooted code (without identifying orientation reversal). The weight for the outer-tree count is the number of distinct signed rooted codes of the same oriented unrooted branch. Absolute branch reversal is not a second symmetry here: the outer orientation modulo reversal has already been normalized so the dominant edges point inward.

The code is prefix-parseable. After dropping one leading sentinel, a node is zero or more child blocks followed by a 0 terminator; each child block is a 1 marker, one sign bit, then the recursively encoded child's data. Sort complete child blocks by their length and bit string. The separate marker distinguishes a node terminator from a child of either sign, and the sentinel preserves the explicit size. Every such code in this computation fits in 35 bits. This produces literal identity keys, not lossy hashes. The adaptive residual verifier independently recomputes the same rooted orbit counts and distinct oriented unrooted classes using a separate signed parenthesis representation.

## Universal branch certificates

First apply known primary seat bounds (the [Ai–Lian bound, Corollary 13 and Lemma 3](https://arxiv.org/html/2608.11667v1); [Dross–Havet Theorem 4 and Corollary 14](https://arxiv.org/html/1812.05167); the [Céroi–Havet three-leaf bound](https://www.sciencedirect.com/science/article/pii/S1571065304002604); and the previously checked [Havet–Thomassé oriented paths](https://www.sciencedirect.com/science/article/pii/S0095895699919457)). For stars use the previously proved pure/mixed degree bounds. For trees with exactly two internal vertices use the directed core edge with all other jobs singletons; each side having k leaves needs at most 2k positions, giving 2+2(b−2)=2b−2. For the many-leaf bound 4b−2ell−4 one does not need to assume a tree is not bi-arborescent: 2b−2 is at most that quantity. An actual bi-arborescence is separately recognized by requiring the entire component beyond each edge at a tested pole to use the same outward or inward orientation continuing away from that pole. In that case the b+ell−1 bound applies; if both signs occur there, there are both kinds of leaves and b+ell−2 is valid.

Then test every directed spine of a branch, with no distinguished attachment-vertex requirement, and recursively obtain certified seats for each component outside the spine. The recursion strictly decreases component order before consulting a memo indexed by the exact oriented unrooted code. A directed path embeds at consecutive positions of a maximum-forward order. At an attachment with distance d to the relevant end of that block, a side of width W guarantees at least ceil((W+d)/2)−d matching exterior neighbors before allocating previous jobs. If P is cumulative order through the current job of order n0 and seat bound u, its sufficient inequality is W≥2P+2(u−n0)+d−1, testable by sorting jobs in decreasing order of 2(u−n0)+d. The separate verifier checks the actual path arcs, recomputes each branch from literal adjacency, partitions all non-core vertices without overlap, and checks the original feedback-neighbor condition by direct arithmetic. The host orders being certified are at least the derived bound, so using an induced subset is allowed.

Finally, for any branch that did not pass this test, search adaptive core injections into ordered central blocks of size ≤6. The finite atlas uses the exact overlap recurrence checked again by the independent half-split score computation. The adapted verifier initializes connected cores at every vertex and computes all directed branch requirements, since the branch has no prescribed root. For one fixed external split per branch, it tests every central pattern, checks a literal core injection's arcs and connectedness, reconstructs each omitted component, and verifies the actual feedback deadlines. This is the same [pinned block proof methodology](https://github.com/derekblair/math-proofs/blob/3e43501e28ce88f5531a2cdf9f5158aec204d184/research/sumner-stable-n-minus-twelve/PROOF.md) with the root constraint removed, not an experiment on finitely many hosts.

| b | Host | Unrooted orientations | Rooted weight | Rooted direct/shape bound | Rooted adaptive | Extra outer classes |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 21 | 5,592 | 42,872 | 42,872 | 0 | 128,616 |
| 11 | 22 | 39,271 | 348,459 | 348,444 | 15 | 348,459 |
| 12 | 23 | 397,720 | 4,158,044 | 4,153,552 | 4,492 | 4,158,044 |

Order 11 has three adaptive branches; all pass width four, twelve exact tree/pattern checks. At order 12 the 526 adaptive orientations have rooted weights 688, 3,684, 68 and 52 at widths three, four, five and six respectively, with 2,980 exact pattern checks. There are **zero uncovered orientations** in any of these three branch censuses.

Run \`./replay.sh\` for the proof accounting and fresh adaptive checks, or \`./replay.sh --fresh\` for the full branch enumeration as well. All files are local, and the arithmetic gates account for every literal and its rooted weight. No published small-order extension or general Sumner theorem is assumed.
