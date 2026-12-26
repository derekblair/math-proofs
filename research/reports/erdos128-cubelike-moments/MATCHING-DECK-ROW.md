# A five-term deletion-deck inequality for the eight-vertex matching

**Scope.** A written, exact graph-density inequality used to strengthen the Erdős #128 relaxation. It excludes a numerical iterate of the previous relaxation, but does not prove a sparse-half bound or solve the conjecture. No Lean or priority claim.

For an n-vertex graph H let p(H) denote its induced density in a triangle-free graph, with n understood from H. For k ≥ 2 let M be the disjoint union of k edges. Let Sⱼ be the star with j arms, each subdivided once, with S₀ a single vertex. For 0 ≤ j < k define Aⱼ to be the disjoint union of Sⱼ, k−j−1 edges, and one isolated vertex. They all have 2k vertices.

**Deletion-deck rule.** Choose nonnegative coefficients a₀,…,aₖ₋₁ such that for each d from 0 through k,

    d·a[d−1] + 2(k−d)·a[d] ≥ 1 + 1[d=1],

where a term with coefficient zero is omitted. Then p(M) ≤ Σⱼ aⱼ p(Aⱼ).

**Proof.** Check each graph on 2k+1 positions. If no vertex deletion yields M, the desired signed card sum is nonnegative. Otherwise start from one deletion that yields M and restore the extra vertex x. It can attach to at most one endpoint of each matched edge, since the graph is triangle-free. If it attaches to d edges, the restored graph is S_d plus k−d disjoint edges. Removing x gives M. There is exactly one additional M card when d=1 (delete the far end of the only arm), and none otherwise: for d≥2, deleting an attached neighbor either leaves an isolate or, in any other kind of deletion, x still has degree at least two. Deleting the neighbor of x in a touched matching edge yields A_(d−1), and there are d such cards. Deleting either endpoint of an untouched edge yields A_d, giving 2(k−d) cards. All omitted positive contributions can only help. This proves the signed sum on every deck. Average over the extra position, or over a uniform (2k+1)-subset followed by a uniform deletion. Weighted graphs follow by finite blowups and limits.

For k=4 choose coefficients (6,15,8,12)/48. The resulting row is

    48 p(4K₂) ≤ 6 p(3K₂ + 2K₁)
                + 15 p(P₃ + 2K₂ + K₁)
                + 8 p(P₅ + K₂ + K₁)
                + 12 p(S₃ + K₁).

The five possible extensions of the negative card give signed sums (0,0,14,0,0). All other decks are automatically nonnegative or were checked explicitly. The [replay](check-matching-deck-row.py) independently enumerates the relevant extensions and their labeled edge cards. Separately the order-nine census matched all 17,073 deletion entries across 1,897 nonisomorphic hosts. Sparse LP search suggested this five-term row; its validity does not depend on the solver. Evaluating it on the saved rounded signed-Gram iterate gives the exact negative value −608237103/250000000000 (signed right minus left). This certifies that the numerical iterate could not be the eight-vertex marginal of *any* nonnegative nine-vertex distribution. It does not establish that all iterates of the old relaxation fail to lift, or that the enlarged relaxation is infeasible.
