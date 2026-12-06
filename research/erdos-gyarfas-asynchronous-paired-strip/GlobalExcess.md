# Bounded excess gives a bounded-order obstruction

Let G be a smallest Erdős–Gyárfás counterexample, if one exists; more generally, the argument applies to a dyadic-free graph of minimum degree three that is minimal under vertex/edge deletion and whose auxiliary graph below is 2-degenerate. Write H for the h high vertices (degree at least four), L for the cubic vertices, and L_j for those with exactly j high neighbors, of sizes l_j.

No two highs are adjacent since their edge could be deleted, and every cubic has a cubic neighbor since otherwise it could be deleted. Thus j=0,1,2. The auxiliary simple graph M has one edge for each L2 midpoint, and is simple because two copies would give C4. Any dyadic cycle of M doubles to a simple dyadic cycle of G. For smallest counterexamples, M is 2-degenerate: a subgraph of minimum degree three in M would itself be a strictly smaller counterexample. This auxiliary reduction is also [Ducoffe–Dumitru, Lemma 3.5](https://arxiv.org/html/2609.28594v1).

Set E = Σ_H(deg_G(v)−4), Δ=2h−l₂, and a=|L|−2h. Counting high incidences gives 4h+E=2l₂+l₁ and hence 2Δ+E=l₁, while 2a=2l₀+l₁+E. In particular a≥0. Reverse a degeneracy elimination to order M with at most two earlier neighbors per vertex. Its total earlier-degree deficit is Δ. Write e_v=deg_G(v)−4≥0 and p_v=deg_G(v)−deg_M(v)≥0; Σe_v=E and Σp_v=l₁. On any prefix P,
   
    cut(P) = 2Σ_(v∈P)(2−in(v)) + Σ_(v∈P)e_v − Σ_(v∈P)p_v
           ≤ 2Δ+E = l₁ ≤ 2a.

A vertex fails to be clean only if it has earlier degree below two or its total auxiliary degree differs from four. There are at most Δ of the first kind and at most E+l₁ of the second kind, since an auxiliary deviation requires e_v+p_v≥1.

If two L2 vertices are adjacent, they must have a common degree-four high neighbor: deleting them leaves every surviving cubic intact and lowers the degree of a high by at most two; without such a common degree-four neighbor the resulting graph would still have minimum degree three. This common center is unique because otherwise G has C4. This is [Bisch's adjacent-cubics restriction](https://ajbisch.github.io/papers/erdos-gyarfas.html). Therefore every M edge with an L2 mate is legitimately marked, and at most 2l₁+3l₀ internal auxiliary edges are unmarked, by counting remaining cubic incidences at L1 and L0. No double ownership is possible without C4.

Remove all nonclean vertices and an endpoint of every unmarked auxiliary edge, only as separators of the fixed total order (the ambient graph and cut counts stay unchanged). The number b removed satisfies

    b ≤ Δ+E+l₁+2l₁+3l₀ = (7l₁+E)/2+3l₀ ≤ 7a.

Every surviving contiguous interval satisfies the marked asynchronous strip theorem in [PROOF.md](PROOF.md), at width at most 2a. Let N(w) be a nondecreasing exclusion length from that theorem, with N(0)=1 and N(1)=2. If no dyadic cycle exists, each interval has length below N(2a), so

    h ≤ (7a+1)N(2a)−1,     |V(G)| = 3h+a ≤ 3(7a+1)N(2a)+a−3.

Thus bounded additive cubic excess gives bounded order in the stated structural model, with no ambient maximum-degree-four assumption. It does not supply any practical bound, prove a positive linear improvement in the cubic fraction, or rule out arbitrary excess. The proof uses the asynchronous theorem and its written graph lift. Lean only checks the elementary accounting endpoints.
