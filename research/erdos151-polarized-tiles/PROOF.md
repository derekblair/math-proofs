# A mixed low-degree subcase of the K4-free clique-transversal bound

Let G be a finite simple K4-free graph of maximum degree at most 12, with at least 60 nonisolated vertices. Let M be the graph formed by the **lone edges** of G, meaning edges belonging to no triangle. Suppose the nonisolated vertices of M can be partitioned into tiles such that each tile induces in M a nonempty complete bipartite graph, and every vertex has at most one incident M edge outside its tile. Then G has a set of at least 13 vertices containing neither a lone edge nor a triangle. In particular its complement is a clique transversal and tau(G)≤|V(G)|−13 (either singleton convention works, since none of our chosen vertices are isolated). The tile assumption holds whenever Δ(M)≤2: every nontrivial path or cycle can be tiled by edges and, if it has odd order, one consecutive three-vertex path. A triangle in M is impossible, so the odd-cycle tile is always an induced P3. The assumption also includes arbitrary complete bipartite components and mixtures of these with paths/cycles.

This gives the desired Left to Solve K4-free bound for the named low-degree slots with H(n)=13 on this additional lone-edge class, including n=61–65 with no isolates. It does not close all Δ(G)≤12 graphs or all H(n)=13 cases. [Left to Solve](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four) still lists the broad next reduction as open. The [public November 29 partial-progress source](https://github.com/SanskarX10/palomar-erdos151) concerns the H≤12 range conditional on the R(3,8) Ramsey input; the [public allocation checkpoint](https://github.com/edisonymy/erdos-lean-research/blob/main/research/erdos151/ALLOCATION_CHECKPOINT.md) separately reports closure of the pure-triangular H=13 face. The mixed tile statement here is not the pure-triangular result, and neither Ramsey verification nor general novelty is claimed.

## Polarized random priorities

Ignore isolated vertices of G. Independently for each M tile choose uniform x∈[0,1] and assign priority x to one bipartition side and 1−x to the other. Vertices outside tiles get independent uniform priorities. Order ties arbitrarily by fixed vertex index. Equal coarse priorities can occur deliberately inside one tile side, but those vertices are independent even in G: two same-side vertices sharing a neighbor in the other side could not be adjacent, as their cross edges are lone. Across independent tile variables ties have probability zero. Each individual priority is uniform.

Choose v if no lone neighbor is earlier and its earlier triangle-bearing neighbors form an independent set. The selected vertices contain no lone edge (its later endpoint fails) and no triangle (its latest vertex fails). In a K4-free graph every nonsingleton maximal clique is exactly a triangle or a lone edge. This proves validity of every output set. OrderingSafety.lean checks the deterministic exclusion of a selected triangle or lone edge, using distinct natural order ranks of the vertices after tie-breaking.

## Local probability, allowing tile correlations

At every v, its triangle-bearing link L is a triangle-free graph: a triangle in the link together with v would form K4. An arbitrary tile outside v can contribute neighbors from only one side, since seeing both sides would complete a triangle along a lone cross edge. Within a single side those neighbors are independent in G. If there is no excluded lone neighbor in such a side, conditional on the currently early vertices outside that side, only certain dangerous neighbors in the side must be late to preserve independence. For k dangerous neighbors a common Bernoulli early indicator with probability x succeeds with probability 1−x if k>0 (1 if k=0), at least the independent-case (1−x)^k. Thus by replacing each correlated independent side separately, the chance of link independence is at least the independent probability f_L(x)=Σ_k i_k(L) x^k(1−x)^(|L|−k), where i_k counts k-element independent subsets.

If v is outside tiles there are no lone edges to it; condition on its priority x and integrate f_L(x) over [0,1]. If v is inside a tile, its internal lone neighbors are all later precisely when x<1/2. No vertex of v's own tile can be a triangle-bearing neighbor of v (same side nonadjacent, opposite side lone). If there is an external lone neighbor y, its priority is independently uniform conditional on x. Requiring it late contributes factor 1−x; any triangle-bearing neighbors of v in that same tile must be on y's very side, so they are then all late too. Dropping those possible early neighbors only helps independence. If y is outside every tile, the same assertion holds trivially. Thus the per-vertex success probability is bounded below by the corresponding integral:
* no lone neighbors: full [0,1], link order ≤12;
* internal lone neighbor(s), no external lone neighbor: [0,1/2], link order ≤11;
* internal lone neighbor(s), one external lone neighbor: [0,1/2] with factor 1−x, link order ≤10.

Padding L with isolated vertices up to the specified upper limit leaves f_L(x) unchanged, since each added vertex multiplies its independence probability by x+(1−x)=1.

## Exact analytical lower bounds for the three integrals

For a triangle-free graph L on t vertices and e edges, i₂=binom(t,2)−e≥binom(t,2)−floor(t²/4) by Mantel. Exact inclusion–exclusion over the three vertex pairs gives

    i₃ = binom(t,3) − (t−2)e + Σ_v binom(deg(v),2)
       ≥ binom(t,3) − (t−1)e + 2e²/t
       ≥ binom(t,3) − t(t−1)²/8.

Here pairs of edges in a triple share a vertex, and no triple includes all three edges. The first inequality is Cauchy–Schwarz; the second is a completed square. Rounded up, this yields i₃≥39,28,19 at t=12,11,10 respectively. All integrands by independent-set size are nonnegative, so discarding large-size contributions gives valid lower bounds. For full t=12 take (i₀,i₁,i₂,i₃)≥(1,12,30,39); the beta integrals give 579/2860. For t=11 at half take (1,11,25,28); exact binomial expansion gives 1756961/8110080.

For t=10 at half with factor 1−x, if L is bipartite with part sizes a and 10−a, both parts are independent and i_k≥binom(a,k)+binom(10−a,k) for k≥1. The right side is minimized at 5,5 by discrete convexity (successive increments of binom(a,k) are increasing in a), with the i₀ contribution 1 rather than 2. Thus the integral is at least that of K5,5, exactly 22957/114688>1/5. If L is not bipartite, take a shortest odd cycle. It is induced and has length ℓ∈{5,7,9}. Each outside vertex has at most floor(ℓ/2) neighbors on it by triangle-freeness; there are at most floor((10−ℓ)²/4) edges among outside vertices by Mantel. Therefore e≤ℓ+(10−ℓ)floor(ℓ/2)+floor((10−ℓ)²/4)≤21. Here i₂≥24, so the lower terms (1,10,24,19) give an even larger exact integral.

All three lower probabilities exceed 1/5, so at least 60 nonisolated vertices imply expectation strictly above 12. Some outcome therefore selects at least 13 vertices. OrderingMargins.lean formally checks all exact rational margins using kernel reduction. The graph-theoretic and probabilistic transfer is established by the written proof, not claimed end-to-end in Lean.

Run python3 -I margins.py and Lean 4.27.0 on OrderingMargins.lean and OrderingSafety.lean. The optional score.cpp/census.sh independently screen the t=11 and t=12 minima using nauty geng -t (compiled separately); they are not premises in the proof. Additional t=10 exact census already agrees with the analytic minimum, but is not necessary.

Separate optional check of the 10-node full catalog:
compile `link10.cpp` with C++20, and pipe pinned `geng -q -t 10`
into the executable. It checks 12,172 triangular-free link graphs,
including the exact matched and unmatched probabilities in LINK10.log.
Neither check is used by the analytic theorem.
