# The uniform sharp cutoff improves to 7(k−1)−1

For every k ≥ 4 and n = 2k−1, the exact strong-clique maximum among C₂ₖ-free graphs of degree cap Δ is nΔ−binom(n,2) for Δ ≥ 7(k−1)−1. The k=3 case follows from the previously Lean-verified stronger C₆ result. Use the matching, weights, upper counts and notation of the [coupled-cutoff proof](https://github.com/derekblair/math-proofs/blob/7fc4da5739a64e3c39277d44e1638173c66963d0/research/dossiers/even-cycle-strong-clique/sharp-all-large-degree/COUPLED-CUTOFF.md). In particular M is a maximum matching of selected edges and m≤n, P is the set of q heavy primaries with at least n−1 selected outside neighbors each, Y is their matched partners, ℓ=n−q, and there are t=m−q≤ℓ nonheavy pairs. Missing edges in P have at least k common ambient neighbors outside M. For q≥k+1 the missing graph B on P has no path on ℓ+2 vertices and has at most ℓq/2 edges. The all-heavy branch is unchanged.

The coupled proof starts with the avoidance budget V₀=ℓ[2n−1+max(0,ℓ−2)] before its separate ℓ=1 saving. It adds deficit upper bound D₀=ℓ(n+2q−1)/2 if q≥k+1 and D₀=binom(n,2) if q≤k. For ℓ≥2, V₀+D₀≤7(k−1)ℓ. At ℓ=1 the sum is 7(k−1)+1. To reach the new cutoff it suffices to recover ℓ edges for ℓ≥2 and two edges when ℓ=1.

## Refine the light-pair budget

Call a nonheavy pair large if an endpoint has at least two selected outside neighbors. In that case its mate has no outside neighbors and no selected contact to Y. Otherwise it has at most two selected outside edges in total. If a nonlarge pair has any selected outside edge, it contributes at most q selected contacts to Y, so its combined contribution is at most q+2. A nonlarge pair with no selected outside edge contributes at most 2q. Therefore its combined maximum is at most q+max(q,2), while the nominal bound for a pair at ℓ≥2 is q+n−2. The saving per nonlarge pair is at least min(ℓ−2,n−4).

For any two large pairs, the edge joining their two mates without outside neighbors cannot be selected. Otherwise use that edge and one outside selected edge from each large endpoint, choosing distinct outside vertices. They replace the two matched edges by three. Those forbidden edges are distinct across pair choices.

If there are a large pairs, pad to ℓ nonheavy pairs with nominal slots if needed. Missing slots have zero contacts, pay at least the nonlarge saving, and the complete graph on all 2ℓ nominal endpoints still bounds the internal edges. Thus the improvement over V₀ is at least

    (ℓ−a) min(ℓ−2,n−4) + binom(a,2).

For ℓ≥4 and n≥7 the minimum expression is at least 2ℓ−3≥ℓ. This follows from min(ℓ−2,n−4)≥2 and from the minimum of 2(ℓ−a)+binom(a,2) at a=2 or a=3. This proves every ℓ≥4 row at the new cutoff.

## One or two missing heavy pairs

For ℓ≤2 the weight-one/weight-two complete graph on P has q≥n−2 vertices. Use the existing even path lemma with target weight n−3=2k−4. Greedily lift every doubled edge with a different common ambient neighbor outside M. This produces an ordinary path of length n−3 between distinct heavy roots x₁,x₂. Any light endpoint with selected contacts to all Y would have contacts to the corresponding y₁,y₂. The four edges x₂y₂,y₂u,uy₁,y₁x₁ would close an ordinary C₂ₖ, disjoint from the interior path. Thus every light endpoint misses at least one possible contact.

At ℓ=2 a matched light pair without an outside edge saves two contacts. A pair with an outside edge has one side forbidden to meet Y by the length-five augmentation. Its other side has at most q−1 selected contacts to Y and the pair has at most n−2=q outside edges. It saves at least one relative to 2q. Thus each of the two pair slots saves at least one, including an absent slot. At ℓ=1 the exterior case saves an additional edge since n−2=q−1. Either case now saves two against V₀.

## Three missing heavy pairs

The general light-pair budget has min(ℓ−2,n−4)=1. It saves at least two, with equality only for a=1 or a=2. If k=4, then q=4 and the deficit bound can be decreased by one. Otherwise G[P] would be empty and its 4-cycle of doubled pairs lifts to an ambient C₈.

For k≥5, q=n−3≥6 is even. If B has fewer than 3q/2 edges the exact integrality improves D₀ by one. Suppose equality. No vertex can have degree at most 1, because deleting it and applying the same Erdős–Gallai bound on q−1 vertices makes the full bound strict. Every component of B has at most four vertices. If a component contains a longest path of four vertices, its two endpoint degree sets each have at least two indices in the same set of three possible path-edge indices. They intersect and close a 4-cycle on those vertices. If the component has a vertex outside the cycle, adjacency from outside to the cycle gives a path on five vertices, a contradiction. A longest path on three vertices uses the same endpoint argument with an even smaller index set. A longest path on at most two vertices is incompatible with minimum degree two. It follows that the edge bound is tight only when B is a disjoint union of K₄ components. Then q≥8 and G[P] is complete multipartite with all parts of size four. List the first vertex of each part, then the second of each part, and so on. Consecutive vertices lie in different parts, so this is a Hamilton path.

Only a=1 or a=2 could still be short of one edge, so at least one slot is nonlarge. Its maximum 2q requires all 2q contacts to Y, with no selected outside edges, since q+2<2q. An absent slot already saves the extra edge. In a real slot uv, both endpoints cannot have all 2q contacts: join the heavy Hamilton path with the five edges through its two matched partners and the selected matching edge uv. The resulting cycle has q+4=2k vertices. The nonlarge slot therefore gives the extra saving. This proves all ℓ=3 rows and finishes the written proof.

The [runnable controls](minus-one-cutoff-check.js) checked 18,133,434 arithmetic rows for 4≤k≤300 and all 3,008 labelled graphs with no path on five vertices up to order six. The check verifies the small equality shapes and the arithmetic budgets. The proof above supplies the graph deductions and the full induction. This extension is a paper proof. The separate pinned Lean theorem at 8(k−1) and the pinned Lean Erdős–Gallai lemma do not certify this stronger threshold.
