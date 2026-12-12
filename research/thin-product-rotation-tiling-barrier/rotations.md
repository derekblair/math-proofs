# Extending the affine-incidence thin-oracle obstruction to rotated tiles

Use the notation and explicit mask of [proof.md](../thin-product-sparse-mask-tiling-barrier/proof.md). Write the scalar trilinear contraction
    F = sum_{(u,v) in W, k in [b]} Z_uv X_uk Y_kv,
where Z has independent entries on W and is structurally zero elsewhere. Recovering all demanded entries via contractions is at least as hard as this scalar task, since their inner product with Z yields F at O(t) extra arithmetic. This note is not a complexity lower bound for either problem.

Extend the previous formal charging model to allow any cyclic choice of the middle coordinate in a call, i.e. thin products over k, u, or v, with arbitrary index subsets and arbitrary returned sets. A call's charge is its advertised preprocessing R²/D^γ plus at least its returned cell count z. (We ignore input, other query costs, and assembly costs.) Returned cells are explicitly materialized, then contracted against the third input. To compute F by such a cover of the demanded triples, a call receives only a box U×V×K and returns selected result cells of that box; arbitrary overlapping boxes and combinations of orientations are allowed. Other exclusions of [proof.md](../thin-product-sparse-mask-tiling-barrier/proof.md), notably no shared preprocessing, variable encodings or other matrix algorithms, still apply.

**Theorem.** If δ(1+γ)≤1/2, any such cover has total charge Ω(tb).

Proof. The middle-k case is already proved: at most 2 R^1.5 D monomials, with D≤R^δ. By symmetry it remains to bound a middle-u call. Then |U|≤D and |V|,|K|≤R. For each k∈K let V_k be the set of v for which the call returns the (v,k) cell, so z=sum_k |V_k|≤R². The Cauchy bound from the original proof, used asymmetrically, gives e(U,V_k)≤|V_k|+|U|√|V_k| (also valid for empty V_k). Thus the coverage is at most
    sum_k e(U,V_k) ≤ z+D sqrt(R z) ≤ z+D R^1.5 ≤ z+R²/D^γ.
For the last step use D^(1+γ)≤R^0.5. The middle-v case is symmetric. Each singleton fallback covers one monomial per unit charge. Summing the cover proves the result.

Hence not even cycling the sparse affine-incidence mask into the inputs, then choosing arbitrary subsets of the new output cells, permits a better bound by independent thin-call tiling of this contraction. New masked tensor constructions, shared representations across tiles, or use of different algebraic routines are outside the obstruction.
