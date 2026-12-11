# Square-root order for the minimum Grundy total domination number

December 8, 2026. For every N≥8, the minimum of the Grundy **total** domination number over N-vertex C₄-free bipartite graphs of minimum degree at least two is Θ(√N). In particular the answer to [Brešar–Henning–Rall, Question 1](https://arxiv.org/pdf/1601.07525) is negative. This is distinct from draft #371, which supplies regular projective-plane counterexamples. The ordinary-incidence-graph decomposition is already Theorem 8.4 of the original paper. A targeted search was not exhaustive, and no first-answer or priority claim is made.

## Lower bound for the full class

Take a bipartition A,B. A legal sequence within one side has a distinct fresh opposite-side witness for every choice. Reversing the witness sequence and interchanging the two sides gives another legal sequence of the same length: earlier selections in the original never hit later witnesses. Consequently the maximum lengths on the two sides coincide; write r for either maximum. A maximum sequence covers the opposite side since the graph has no isolates and otherwise can be extended. Combining the two side sequences gives total length 2r, which is also an upper bound by restriction to each side. This is the argument underlying Proposition 8.3 and Theorem 8.4.

Let Δ be the maximum degree. Pick a vertex v of degree Δ, say in A. For each b in N(v), choose a_b in N(b) minus {v}, possible because the minimum degree is at least two. Any repeated a_b, or any incidence from a_b to another b′ in N(v), would make a four-cycle through v. Thus the choices a_b, in any order, give a legal one-side sequence of length Δ with witnesses b. Hence r≥Δ. Since any side sequence of maximum length covers the other side and each selection covers at most Δ vertices, rΔ≥max(|A|,|B|)≥N/2. Therefore γ_gr^t=2r≥√(2N).

## Matching order, for every sufficiently large graph order

For a simple graph H with no isolates, let S(H) be its incidence graph, equivalently the graph obtained by subdividing every edge once. If H has t vertices and c components, then γ_gr^t(S(H))=2(t−c). To see this, a legal sequence of original vertices of H must leave at least one vertex unchosen in each component: the last original vertex of a completely selected component has all its incident edges already covered. Conversely choose a rooted spanning tree of each component and select nonroots in descendant-before-ancestor order. The edge to the parent is a fresh witness at each step. Then use the same side-length equality as above.

Taking H=K_t gives a C₄-free connected bipartite example of minimum degree two and order t(t+1)/2. Simplicity forbids a four-cycle because two distinct subdividing vertices cannot have the same pair of endpoints. To hit **every** order N≥8, choose t minimal with t(t+1)/2≥N. Then 2t≤N: for t=4 this holds by N≥8, and for t≥5 it follows from N≥t(t−1)/2+1. Starting with a t-cycle, add arbitrary unused edges up to exactly N−t edges. This is feasible since t≤N−t≤binom(t,2). Subdivide every edge. The order becomes N and γ_gr^t=2(t−1)=O(√N).

## Fixed higher minimum degree

For any fixed integer d≥2 and prime power q≥d, take d distinct inputs x_i in F_q. One side consists of all d q ordered points (x_i,y). The other side consists of q² affine functions y=ax+b. Each function contains d points and each point lies on q functions. Two distinct functions cannot share two points, so the incidence graph has no four-cycles and minimum degree d. Its common one-side length is at most d q, the size of the point side. Its order is q²+d q, so for each fixed d the square-root upper order persists along an infinite family. This standard transversal-design ingredient is included only as calibration; no assertion that the best constant is independent of d.

## Exact author controls

Run `node research/dossiers/grundy-total-sharp-square-root/check.cjs`. The two covered-set recurrences directly reproduce the subdivision value for 814 labeled graphs with no isolates through five original vertices (27,528 states). The controls also check 243 exact orders and 22 small transversal parameter pairs (29,900 incidence pairs). No Lean or independent review is claimed here.
