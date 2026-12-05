module

public import K4D9B.Cnt
public import K4D9B.Bank9
public import K4D9R.PureMath
public import K4D9B.Ch.B9K

/-!
K4D9B.B379 — the `[4,1]` 9-vertex closure (DESIGN_REST_NEON §8(b); native, Neon review pending): a 7-sparse 9-set with
≥ 22 C-edges is Bank9 rep 379, which contains K5 on labels 0..4, so no disjoint C-triangle exists (`k5m_k3`).
-/

@[expose] public section
namespace K4D9B.B379
open scoped Classical
open SimpleGraph KGen K4D10M K4D10F K4D10S.CS K4D9B K4D9B.L K4D9B.St

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem k5_379 : ∀ i < 5, ∀ j < 5, i ≠ j → has 2382012915079184588394317268263402013182 i j = true := by decide +kernel

theorem e379 : ecnt 9 2382012915079184588394317268263402013182 = 22 := by decide +kernel

/-- a 7-sparse 9-set has ≤ 22 C-edges (Bank9: every rep has `ecnt < 22` except rep 379 with `ecnt = 22`) -/
theorem le22_9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (A : Finset V) (hA : A.card = 9) : (inK C A).card ≤ 22 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨k, hk, -, e, h1, h2, h3, h4⟩ := K4D9B.B9.bank9_viable G hC8 C hC hsp A hA (by omega)
  have hL : Lab 9 (edgeInducedGraph G C hC.1) A e (bank9.getD k 0) := by
    refine ⟨h1, h2, h3, fun x hx y hy => ?_⟩
    rw [← h4 x y hx hy, K4D9B.E9.gl_true]
    exact ⟨fun h => ⟨hx, hy, h⟩, fun h => h.2.2⟩
  have hE := K4D9B.St.inK_le_ecnt hL
  have hb := K4D9B.Ch.B9K.all_mem _ (K4D9B.L.getD_mem' (c := bank9) hk)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  rcases hb with hb | hb
  · omega
  · rw [hb, e379] at hE
    omega

local macro "dne" hne:term : tactic =>
  `(tactic| first | exact SimpleGraph.ne_of_adj _ ‹_› | assumption | (apply $hne <;> assumption))

/-- a 9-set with ≥ 22 C-edges contains K5 (Bank9 rep 379), so no disjoint triangle -/
theorem k5_9 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4) (C : Finset (Sym2 V))
    (hC : CCKP43M.IsStrongCliqueSet G C) (hsp : ∀ K : Finset V, K.card = 7 → (inK C K).card ≤ 17)
    (A : Finset V) (hA : A.card = 9) (h22 : 22 ≤ (inK C A).card) (B : Finset V) (hd : Disjoint A B)
    (hB : K4D9R.K3Hyp (edgeInducedGraph G C hC.1) B) : False := by
  obtain ⟨k, hk, -, e, h1, h2, h3, h4⟩ := K4D9B.B9.bank9_viable G hC8 C hC hsp A hA (by omega)
  have hL : Lab 9 (edgeInducedGraph G C hC.1) A e (bank9.getD k 0) := by
    refine ⟨h1, h2, h3, fun x hx y hy => ?_⟩
    rw [← h4 x y hx hy, K4D9B.E9.gl_true]
    exact ⟨fun h => ⟨hx, hy, h⟩, fun h => h.2.2⟩
  have hE := K4D9B.St.inK_le_ecnt hL
  have hmem := K4D9B.L.getD_mem' (c := bank9) hk
  have hb := K4D9B.Ch.B9K.all_mem _ hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  have hTA : bank9.getD k 0 = 2382012915079184588394317268263402013182 := by omega
  rw [hTA] at hL
  obtain ⟨-, -, -, hadj⟩ := hL
  have a : ∀ i < 5, ∀ j < 5, i ≠ j → (edgeInducedGraph G C hC.1).Adj (e i) (e j) :=
    fun i hi j hj hij => (hadj i (by omega) j (by omega)).2 (k5_379 i hi j hj hij)
  obtain ⟨b0, b1, b2, n0, n1, n2, d01, d02, d12⟩ := K4D9R.tri_of _ B hB
  have c01 := a 0 (by norm_num) 1 (by norm_num) (by norm_num)
  have c02 := a 0 (by norm_num) 2 (by norm_num) (by norm_num)
  have c03 := a 0 (by norm_num) 3 (by norm_num) (by norm_num)
  have c04 := a 0 (by norm_num) 4 (by norm_num) (by norm_num)
  have c12 := a 1 (by norm_num) 2 (by norm_num) (by norm_num)
  have c13 := a 1 (by norm_num) 3 (by norm_num) (by norm_num)
  have c14 := a 1 (by norm_num) 4 (by norm_num) (by norm_num)
  have c23 := a 2 (by norm_num) 3 (by norm_num) (by norm_num)
  have c24 := a 2 (by norm_num) 4 (by norm_num) (by norm_num)
  have c34 := a 3 (by norm_num) 4 (by norm_num) (by norm_num)
  have m0 := h1 0 (by norm_num)
  have m1 := h1 1 (by norm_num)
  have m2 := h1 2 (by norm_num)
  have m3 := h1 3 (by norm_num)
  have m4 := h1 4 (by norm_num)
  refine K4D9R.k5m_k3 (K4D10G.Cell43.sc_of G C hC) (K4D10G.Cell43.free_of G hC8) (e 0) (e 1) (e 2) (e 3) (e 4) b0 b1 b2 ?_
    c01 c02 c03 c04 c12 c13 c14 c23 c24 d01 d02 d12
  have hne : ∀ {x y : V}, x ∈ A → y ∈ B → x ≠ y := fun hx hy h => Finset.disjoint_left.1 hd hx (h ▸ hy)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ?_⟩ <;> dne hne

end K4D9B.B379
end
