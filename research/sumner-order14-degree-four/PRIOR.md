# Independent audit of the unconditional median-path bound and degree-five extension

BASE.md is the original exact-result note. The mathematical proof and experimental controls are separated here. The original result is correct: every order-14 tree that admits a leaf parent of opposite degree at least six is 25-unavoidable. The exact census gives 10,723 classes modulo isomorphism and global reversal. No order-13 or order-16 claim is assumed.

The extension considers the 54,032 such classes for opposite degree at least five. The definite bounds from the refined method are 53,516 at most 25 and 53,802 at most 26. Thus 516 classes are not certified at host size 25 and 230 are not certified at size 26 by this method. These are not counterexamples, lower bounds or unresolved-by-all-method claims. The table lists precise upper bounds selected by this particular certificate procedure.

| Selected upper bound | Classes |
|---:|---:|
|20|49|
|21|788|
|22|3856|
|23|14346|
|24|19513|
|25|14964|
|26|286|
|27|192|
|28|20|
|29|18|

## Proof audit

A median order maximizes the number of forward edges. Moving the first vertex of any interval to the end, or moving the last to the start, cannot strictly increase that number. Thus the first vertex beats at least half of the other interval vertices, and at least half of those vertices beat the last one. The special two-position case means each consecutive pair is a forward arc. Any local median order in the stated sense suffices.

Place the directed path at its consecutive positions and put the inward/outward components wholly on separate external sides. If the relevant path endpoint distance is d, the corresponding left or right feedback interval has L+d other vertices; at most d of the useful neighbors are on the path, giving ceil((L+d)/2)−d guaranteed in the appropriate external block. If P prior vertices have been consumed on this side, the block length needed for a branch with certified host bound u satisfies ceil((L+d)/2)−d−P≥u, or equivalently L≥2(u+P)+d−1. Only actual embedded vertices count as consumed. A connected component of the tree after deleting the path has exactly one attachment edge, because two would form a cycle. All reserved candidate vertices have the correct attaching direction, independent of where the attachment vertex of the branch is embedded.

Writing S=P+n_C and t=2(u−n_C)+d gives the exact per-job width 2S+t−1. If consecutive jobs b then a have t_a≥t_b, in the swapped order the completion for a is earlier, and that for b at the same summed position as old a has no larger tail. Exchange preserves or reduces the maximum, proving the schedule's optimality for this conservative bound (not for actual embeddings).

## Bounds actually invoked and recursive extension

- The code's path test is correct: the two local incident signs are equal at every inner position if and only if all inner positions are sources/sinks along the path, i.e. the path is antidirected. The only tournament/path Hamiltonian exceptions in Havet–Thomassé are the antidirected paths at odd orders 3, 5 and 7. Those paths occur in one extra vertex by extending the oriented path to even order and restricting. No exception assumption about larger paths is needed.
- Ai–Lian Lemmas 2–3 directly give n+k−1 for a one-sided arborescence, with k its directional leaves, and n+k_I+k_O−2 for nontrivial in- and out-sides. The equality in the latter formula counts the two median-order intervals sharing just their root. The procedure counts each terminal nonroot vertex, including a terminal adjacent to the root. It correctly does not count the arborescence root when its undirected degree is one. The per-branch recursion checks a constant sign from the root, not degree conditions alone.
- For the four-vertex mixed star, a five-vertex tournament has a vertex of outdegree two or three by its degree sum of ten (at most one vertex can have degree four). Three-leaf trees of order at least five use Céroi–Havet's n+1 result; four-leaf trees use their 2n−2 result. If there are exactly two internal vertices, they share an edge, along which the general directed-path rule with singleton branches gives 2n−2. A star is a bi-arborescence.
- General baseline ceil((18n−23)/7) is Ai–Lian Theorem 1. The new refined check also takes Dross–Havet's ceil(3(n+k)/2−2), and Ai–Lian's 4n−2k−4 only when the exact root scan excludes all bi-arborescence roots; k is undirected leaf count. These are alternative independently proved upper bounds.
- If a branch has order at most eight, take the minimum also with the directed-path bound computed recursively for that branch. Every component off any nonempty path is strictly smaller than its tree. Hence this is a finite induction from singleton/path bases using the same written theorem, not an empirical extrapolation. All bounds and the path minimization are invariant under global reversal, so the reversal-canonical memo is valid. Recursion is optional and branches larger than eight retain proved baseline bounds.

Primary: [Ai–Lian, arXiv:2608.11667v1, (1),(2), Lemmas 2–3, Theorem 1 and Corollary 13](https://arxiv.org/html/2608.11667v1); [Dross–Havet, arXiv:1812.05167, few-leaf bound](https://arxiv.org/html/1812.05167); [Havet–Thomassé, JCTB 78 (2000)](https://www.sciencedirect.com/science/article/pii/S0095895699919457); [Céroi–Havet, DAM 141 (2004)](https://www.sciencedirect.com/science/article/pii/S0166218X03003664).

## Counts and independent literal validation

For each eligible sign, reverse all arrows if necessary to place the certificate leaf outward. Enumerate d≥5 inward components and the remaining outward components after reserving an outward singleton. Inward total 13−s and outward residual s−1 imply every generated branch has at most eight vertices. Rooted signed child multisets are complete by structural recursion; a second generator independently grafts one nonroot leaf in either direction at every possible preceding vertex, which is exhaustive by deletion of a nonroot leaf. Both generators agree on exact signed rooted keys in orders 1–8: 1,2,7,26,107,458,2058,9498. Re-rooting at every vertex and testing both global directions gives a complete code for unrooted classes modulo reversal; exact-d populations can overlap, so use the union. The refined code also checks that every newly seen representative actually satisfies its claimed eligibility.

The literal audit independently constructs local median orders by selecting maximum strict rotations starting from reverse order, verifying both endpoint feedback inequalities for every interval. On 92 actual eligible representatives, each tested in five deterministic host families (including transitive, residues of a Paley blowup, cyclic orientation, mixed modules and seeded), it independently rebuilt branch memberships, searched injections into actual in-/out-neighbor slots, and verified all tree arcs. This checked 460 full embeddings, 3,615 branches and 5,980 arcs in addition to the original random controls. The universal theorem comes from the written proof plus complete finite certificate census, not a random host census.

Run `node original-check.js` and `node refined-check.js` under Node.js. Exact logs record both outputs. No Lean verification or priority claim. The order-16 reference mentioned in BASE.md is not evidence and is unused.
