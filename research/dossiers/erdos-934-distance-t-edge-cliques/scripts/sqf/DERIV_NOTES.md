# Checkpoint notes (my re-derivation of Neon E934-12 Lemmas A-D), 2026-12-06
- Lemma A OK: B = endpoints of balanced edges (balanced = both endpoints window vertices), so a in A'\B has all E'-edges unbalanced;
  theta j W(A'\B) <= (1-theta) j * 2#unbal + sum s w.  omega <= (7 + 2(1-theta)K_U/theta + 2/(theta q)) eps'.
- Lemma B identity OK. |sum_B q delta| <= sum_bal (x+y-j) + eta1 j #unbal (Neon has 2 eta1, conservative).
  L2^2: GAP in Neon constant: (1/2-eta1) j sum_B delta^2 <= c sum Q+ + eta1^2 j^2 (sum_B s + 2#unbal); Neon omits the 2#unbal term
  (balanced-edge count at a >= q(a)-unb(a) >= (1/2-eta1)j - s(a) - unb(a)). Extra K: 2 eta1^2 K_U/((1/2-eta1) q) = 4/((1/2-eta1) q^3).
  c = max(1/2, eta1/(2 theta)) suffices (Neon uses max(1/2, 1/(4 theta)), conservative).
- Lemma C recursion derived exactly: b_k(z) = -c^B_{k-1}(Δ-n_B(z))/Δ on A_{t-1};
  on B: (-1/2)^{k-1}[(m-w)/Δ - (Δ-j)/(2Δ)] + c^B_{k-1}((m+n_B)/Δ - 1). ||b_k||_1 <= [Δ|A_{t-1}| - Σ_B m + Σ_B((w-m)+(Δ-j)/2+(Δ-J)+s+unb)]/Δ.
- Lemma D: POINTWISE suffices: N_ij(v,w) <= Δ^{min(i,j)}, |ψ(i)ψ(j)| = 2^{-i-j}; sum <= (3+2/(Δ-2))(Δ/4)^{t-2}/(1-4/Δ);
  times 4^t/Δ^{t-1} = 16/Δ  ->  <= 48.7/Δ (Δ>=324) + 6.06/Δ marginal => c_Δ = 55/Δ.
- [Later, E934-13] The 'GAP in Neon constant' above was REFUTED: E934-12 sums over all E'-edges with c=max(1/2,1/(4theta)), needing no unb term. My route is also valid (conservative). Lemma C must use G-edges (fixed).
