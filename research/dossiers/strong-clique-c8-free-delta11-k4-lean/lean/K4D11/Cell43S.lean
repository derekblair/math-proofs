module

public import K4D11.Acct
public import K4D11.Realize

/-!
  `K4D11.Cell43S`: the sparse `(4,3)` sub-cell (`PROOF_K4D11.md` §7): `|U| = 4` and `≤ 15` edges of
  `C` avoiding `U` give `|C| ≤ 56` at `Δ = 11`. Otherwise `Σ n_x ≥ 36 + |F|`, `|F| ≥ 4` (so
  `G[U]` has `≤ 2` edges) and every `n_x ≥ 9`. A generated 4-vertex case tree (`tools/gen_s43.py`)
  finds a 4-cycle `abcd` of `U` whose steps are non-adjacent (`c4F`), or with one adjacent step
  `ab` routed through common neighbours of `a, b` inside `N(c)` (`c4P`, `≥ 7 + 7 - 11`), closing a
  `C₈`. Native, Neon review pending.
-/

namespace K4D11

open SimpleGraph KGen KGLow K4D12

-- keep lint logs (which embed the absolute source path) out of the .olean, so cold replay is byte-identical
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

@[expose] public section

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma sym2_ne_r {a b c d : V} (hc : b ≠ c) (hd : b ≠ d) : s(a, b) ≠ s(c, d) := fun h => by
  have hb : b ∈ s(c, d) := h ▸ Sym2.mem_mk_right a b
  rcases Sym2.mem_iff.mp hb with h' | h'
  · exact hc h'
  · exact hd h'

lemma sym2_ne_l {a b c d : V} (hc : a ≠ c) (hd : a ≠ d) : s(a, b) ≠ s(c, d) := fun h => by
  have ha : a ∈ s(c, d) := h ▸ Sym2.mem_mk_left a b
  rcases Sym2.mem_iff.mp ha with h' | h'
  · exact hc h'
  · exact hd h'

lemma mem_inducedEdges_of {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {a b : V}
    (ha : a ∈ U) (hb : b ∈ U) (hab : G.Adj a b) : s(a, b) ∈ inducedEdges G U :=
  Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hab, fun v hv => by
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩

lemma three_edges {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {a b c d e f : V}
    (ha : a ∈ U) (hb : b ∈ U) (hab : G.Adj a b) (hc : c ∈ U) (hd : d ∈ U) (hcd : G.Adj c d)
    (he : e ∈ U) (hf : f ∈ U) (hef : G.Adj e f) (h1 : s(a, b) ≠ s(c, d)) (h2 : s(a, b) ≠ s(e, f))
    (h3 : s(c, d) ≠ s(e, f)) : 3 ≤ (inducedEdges G U).card := by
  have hsub : ({s(a, b), s(c, d), s(e, f)} : Finset (Sym2 V)) ⊆ inducedEdges G U := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_inducedEdges_of ha hb hab
    · exact mem_inducedEdges_of hc hd hcd
    · exact mem_inducedEdges_of he hf hef
  have := Finset.card_le_card hsub
  rwa [Finset.card_eq_three.mpr ⟨_, _, _, h1, h2, h3, rfl⟩] at this

/-- A 4-cycle `abcd` of `U` with non-adjacent steps `bc, cd, da` and diagonal `ac`, all `n ≥ 9`,
`deg c ≤ 11`: the step `ab` has `≥ 3` realizers in `N(c)`, closing a `C₈`. -/
theorem c4P {G : SimpleGraph V} [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    {C : Finset (Sym2 V)} (hC : CCKP43M.IsStrongCliqueSet G C) {U : Finset V} {a b c d : V}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) (hd : d ∈ U) (hnd : [a, b, c, d].Nodup)
    (nbc : ¬ G.Adj b c) (ncd : ¬ G.Adj c d) (nda : ¬ G.Adj d a) (nac : ¬ G.Adj a c)
    (hdc : G.degree c ≤ 11)
    (na : 9 ≤ (extNbrs C U a).card) (nb : 9 ≤ (extNbrs C U b).card)
    (nc : 9 ≤ (extNbrs C U c).card) (nd : 9 ≤ (extNbrs C U d).card) : False := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := nodup4 hnd
  have rac := realize_ge hC8 hC ha hc d13 nac na nc
  have rbc := realize_ge hC8 hC hb hc d23 nbc nb nc
  have r3 := realize_ge hC8 hC hc hd d34 ncd nc nd
  have r4 := realize_ge hC8 hC hd ha (Ne.symm d14) nda nd na
  -- `R(a,c) ∪ R(b,c) ⊆ N(c)`
  have hunion : (Rz G U a c ∪ Rz G U b c).card ≤ 11 := by
    have hsub : Rz G U a c ∪ Rz G U b c ⊆ G.neighborFinset c := by
      intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · exact (G.mem_neighborFinset _ _).mpr (mem_Rz h).2.1
      · exact (G.mem_neighborFinset _ _).mpr (mem_Rz h).2.1
    have := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree] at this
    omega
  have hui := Finset.card_union_add_card_inter (Rz G U a c) (Rz G U b c)
  exact c8_of_c4_realizers hC8 ha hb hc hd hnd (R1 := Rz G U a c ∩ Rz G U b c)
    (R2 := Rz G U b c) (R3 := Rz G U c d) (R4 := Rz G U d a)
    (fun r h => ⟨(mem_Rz (Finset.mem_inter.mp h).1).1, (mem_Rz (Finset.mem_inter.mp h).2).1,
      (mem_Rz (Finset.mem_inter.mp h).1).2.2⟩)
    (fun r h => mem_Rz h) (fun r h => mem_Rz h) (fun r h => mem_Rz h)
    (by omega) (by omega) (by omega) (by omega)

/-- **Sparse `(4,3)`.** -/
theorem sparse43 (G : SimpleGraph V) [DecidableRel G.Adj] (hC8 : IsC2kFree G 4)
    (C : Finset (Sym2 V)) (hC : CCKP43M.IsStrongCliqueSet G C)
    (U : Finset V) (hdeg : ∀ x ∈ U, G.degree x ≤ 11) (hU : U.card = 4)
    (hout : (C.filter fun e => ∀ v ∈ e, v ∉ U).card ≤ 15) : C.card ≤ 56 := by
  by_contra hlt
  push Not at hlt
  have hac := acct_raw G C hC.1 U
  have hIF := two_mul_inducedEdges_add_complEdges G U
  rw [hU] at hIF
  have hsumF := two_mul_complEdges_eq_sum_complDeg G U
  have hS : 36 + (complEdges G U).card ≤ ∑ x ∈ U, (extNbrs C U x).card := by omega
  have hrow : ∀ x ∈ U, (extNbrs C U x).card ≤ 8 + complDeg G U x := fun x hx => by
    have := n_eq G C hC.1 U hx (hdeg x hx); rw [hU] at this; omega
  have hG : ∑ x ∈ U, (8 + complDeg G U x) = 32 + 2 * (complEdges G U).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hU]
    omega
  have hF4 : 4 ≤ (complEdges G U).card := by
    have := Finset.sum_le_sum hrow
    omega
  have h3e : 3 ≤ (inducedEdges G U).card → False := fun h => by omega
  have hn9 : ∀ x ∈ U, 9 ≤ (extNbrs C U x).card := fun l hl => by
    have hsp : ∑ x ∈ U, (extNbrs C U x).card + (8 + complDeg G U l) ≤
        ∑ x ∈ U, (8 + complDeg G U x) + (extNbrs C U l).card :=
      sum_le_special (fun x => (extNbrs C U x).card) (fun x => 8 + complDeg G U x) hrow hl
    have hsplit := complEdges_le_complDeg_add G U hl
    have hIF' := two_mul_inducedEdges_add_complEdges G (U.erase l)
    rw [Finset.card_erase_of_mem hl, hU] at hIF'
    omega
  obtain ⟨w1, hw1⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  have h3 : 2 < (U.erase w1).card := by rw [Finset.card_erase_of_mem hw1]; omega
  obtain ⟨w2, hw2, w3, hw3, w4, hw4, h23, h24, h34⟩ := Finset.two_lt_card.mp h3
  obtain ⟨h21, hw2⟩ := Finset.mem_erase.mp hw2
  obtain ⟨h31, hw3⟩ := Finset.mem_erase.mp hw3
  obtain ⟨h41, hw4⟩ := Finset.mem_erase.mp hw4
  have h12 := Ne.symm h21
  have h13 := Ne.symm h31
  have h14 := Ne.symm h41
  have hn1 := hn9 w1 hw1
  have hn2 := hn9 w2 hw2
  have hn3 := hn9 w3 hw3
  have hn4 := hn9 w4 hw4
  by_cases a12 : G.Adj w1 w2
  · by_cases a13 : G.Adj w1 w3
    · by_cases a14 : G.Adj w1 w4
      · exact h3e (three_edges hw1 hw2 a12 hw1 hw3 a13 hw1 hw4 a14 (sym2_ne_r (Ne.symm h12) h23) (sym2_ne_r (Ne.symm h12) h24) (sym2_ne_r (Ne.symm h13) h34))
      · by_cases a23 : G.Adj w2 w3
        · exact h3e (three_edges hw1 hw2 a12 hw1 hw3 a13 hw2 hw3 a23 (sym2_ne_r (Ne.symm h12) h23) (sym2_ne_l h12 h13) (sym2_ne_l h12 h13))
        · by_cases a24 : G.Adj w2 w4
          · exact h3e (three_edges hw1 hw2 a12 hw1 hw3 a13 hw2 hw4 a24 (sym2_ne_r (Ne.symm h12) h23) (sym2_ne_l h12 h14) (sym2_ne_r (Ne.symm h23) h34))
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw2 a12 hw1 hw3 a13 hw3 hw4 a34 (sym2_ne_r (Ne.symm h12) h23) (sym2_ne_r h23 h24) (sym2_ne_l h13 h14))
            · exact c4P hC8 hC hw2 hw1 hw4 hw3 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a14 (fun h => a34 h.symm) (fun h => a23 h.symm) a24 (hdeg _ hw4) hn2 hn1 hn4 hn3
    · by_cases a14 : G.Adj w1 w4
      · by_cases a23 : G.Adj w2 w3
        · exact h3e (three_edges hw1 hw2 a12 hw1 hw4 a14 hw2 hw3 a23 (sym2_ne_r (Ne.symm h12) h24) (sym2_ne_l h12 h13) (sym2_ne_r (Ne.symm h24) (Ne.symm h34)))
        · by_cases a24 : G.Adj w2 w4
          · exact h3e (three_edges hw1 hw2 a12 hw1 hw4 a14 hw2 hw4 a24 (sym2_ne_r (Ne.symm h12) h24) (sym2_ne_l h12 h14) (sym2_ne_l h12 h14))
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw2 a12 hw1 hw4 a14 hw3 hw4 a34 (sym2_ne_r (Ne.symm h12) h24) (sym2_ne_r h23 h24) (sym2_ne_l h13 h14))
            · exact c4P hC8 hC hw4 hw1 hw3 hw2 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a13 (fun h => a23 h.symm) a24 (fun h => a34 h.symm) (hdeg _ hw3) hn4 hn1 hn3 hn2
      · by_cases a23 : G.Adj w2 w3
        · by_cases a24 : G.Adj w2 w4
          · exact h3e (three_edges hw1 hw2 a12 hw2 hw3 a23 hw2 hw4 a24 (sym2_ne_l h12 h13) (sym2_ne_l h12 h14) (sym2_ne_r (Ne.symm h23) h34))
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw2 a12 hw2 hw3 a23 hw3 hw4 a34 (sym2_ne_l h12 h13) (sym2_ne_r h23 h24) (sym2_ne_l h23 h24))
            · exact c4P hC8 hC hw3 hw2 hw4 hw1 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a24 (fun h => a14 h.symm) a13 a34 (hdeg _ hw4) hn3 hn2 hn4 hn1
        · by_cases a24 : G.Adj w2 w4
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw2 a12 hw2 hw4 a24 hw3 hw4 a34 (sym2_ne_l h12 h14) (sym2_ne_r h23 h24) (sym2_ne_l h23 h24))
            · exact c4P hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a23 a34 (fun h => a14 h.symm) a13 (hdeg _ hw3) hn1 hn2 hn3 hn4
          · by_cases a34 : G.Adj w3 w4
            · exact c4F hC8 hC hw1 hw3 hw2 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a13 (fun h => a23 h.symm) a24 (fun h => a14 h.symm) (by omega : 6 ≤ (extNbrs C U w1).card) (by omega : 6 ≤ (extNbrs C U w3).card) (by omega : 6 ≤ (extNbrs C U w2).card) (by omega : 6 ≤ (extNbrs C U w4).card)
            · exact c4P hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a23 a34 (fun h => a14 h.symm) a13 (hdeg _ hw3) hn1 hn2 hn3 hn4
  · by_cases a13 : G.Adj w1 w3
    · by_cases a14 : G.Adj w1 w4
      · by_cases a23 : G.Adj w2 w3
        · exact h3e (three_edges hw1 hw3 a13 hw1 hw4 a14 hw2 hw3 a23 (sym2_ne_r (Ne.symm h13) h34) (sym2_ne_l h12 h13) (sym2_ne_r (Ne.symm h24) (Ne.symm h34)))
        · by_cases a24 : G.Adj w2 w4
          · exact h3e (three_edges hw1 hw3 a13 hw1 hw4 a14 hw2 hw4 a24 (sym2_ne_r (Ne.symm h13) h34) (sym2_ne_r (Ne.symm h23) h34) (sym2_ne_l h12 h14))
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw3 a13 hw1 hw4 a14 hw3 hw4 a34 (sym2_ne_r (Ne.symm h13) h34) (sym2_ne_l h13 h14) (sym2_ne_l h13 h14))
            · exact c4P hC8 hC hw4 hw1 hw2 hw3 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a24 h.symm) (hdeg _ hw2) hn4 hn1 hn2 hn3
      · by_cases a23 : G.Adj w2 w3
        · by_cases a24 : G.Adj w2 w4
          · exact h3e (three_edges hw1 hw3 a13 hw2 hw3 a23 hw2 hw4 a24 (sym2_ne_l h12 h13) (sym2_ne_r (Ne.symm h23) h34) (sym2_ne_r (Ne.symm h23) h34))
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw3 a13 hw2 hw3 a23 hw3 hw4 a34 (sym2_ne_l h12 h13) (sym2_ne_l h13 h14) (sym2_ne_l h23 h24))
            · exact c4P hC8 hC hw2 hw3 hw4 hw1 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a34 (fun h => a14 h.symm) a12 a24 (hdeg _ hw4) hn2 hn3 hn4 hn1
        · by_cases a24 : G.Adj w2 w4
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw3 a13 hw2 hw4 a24 hw3 hw4 a34 (sym2_ne_r (Ne.symm h23) h34) (sym2_ne_l h13 h14) (sym2_ne_l h23 h24))
            · exact c4F hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a14 h.symm) (by omega : 6 ≤ (extNbrs C U w1).card) (by omega : 6 ≤ (extNbrs C U w2).card) (by omega : 6 ≤ (extNbrs C U w3).card) (by omega : 6 ≤ (extNbrs C U w4).card)
          · by_cases a34 : G.Adj w3 w4
            · exact c4P hC8 hC hw4 hw3 hw2 hw1 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) (fun h => a23 h.symm) (fun h => a12 h.symm) a14 (fun h => a24 h.symm) (hdeg _ hw2) hn4 hn3 hn2 hn1
            · exact c4F hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a14 h.symm) (by omega : 6 ≤ (extNbrs C U w1).card) (by omega : 6 ≤ (extNbrs C U w2).card) (by omega : 6 ≤ (extNbrs C U w3).card) (by omega : 6 ≤ (extNbrs C U w4).card)
    · by_cases a14 : G.Adj w1 w4
      · by_cases a23 : G.Adj w2 w3
        · by_cases a24 : G.Adj w2 w4
          · exact h3e (three_edges hw1 hw4 a14 hw2 hw3 a23 hw2 hw4 a24 (sym2_ne_r (Ne.symm h24) (Ne.symm h34)) (sym2_ne_l h12 h14) (sym2_ne_r (Ne.symm h23) h34))
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw4 a14 hw2 hw3 a23 hw3 hw4 a34 (sym2_ne_r (Ne.symm h24) (Ne.symm h34)) (sym2_ne_l h13 h14) (sym2_ne_l h23 h24))
            · exact c4F hC8 hC hw1 hw2 hw4 hw3 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a24 (fun h => a34 h.symm) (fun h => a13 h.symm) (by omega : 6 ≤ (extNbrs C U w1).card) (by omega : 6 ≤ (extNbrs C U w2).card) (by omega : 6 ≤ (extNbrs C U w4).card) (by omega : 6 ≤ (extNbrs C U w3).card)
        · by_cases a24 : G.Adj w2 w4
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw1 hw4 a14 hw2 hw4 a24 hw3 hw4 a34 (sym2_ne_l h12 h14) (sym2_ne_l h13 h14) (sym2_ne_l h23 h24))
            · exact c4P hC8 hC hw1 hw4 hw3 hw2 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) (fun h => a34 h.symm) (fun h => a23 h.symm) (fun h => a12 h.symm) a13 (hdeg _ hw3) hn1 hn4 hn3 hn2
          · by_cases a34 : G.Adj w3 w4
            · exact c4P hC8 hC hw1 hw4 hw2 hw3 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) (fun h => a24 h.symm) a23 (fun h => a13 h.symm) a12 (hdeg _ hw2) hn1 hn4 hn2 hn3
            · exact c4P hC8 hC hw4 hw1 hw2 hw3 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a24 h.symm) (hdeg _ hw2) hn4 hn1 hn2 hn3
      · by_cases a23 : G.Adj w2 w3
        · by_cases a24 : G.Adj w2 w4
          · by_cases a34 : G.Adj w3 w4
            · exact h3e (three_edges hw2 hw3 a23 hw2 hw4 a24 hw3 hw4 a34 (sym2_ne_r (Ne.symm h23) h34) (sym2_ne_l h23 h24) (sym2_ne_l h23 h24))
            · exact c4P hC8 hC hw3 hw2 hw1 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) (fun h => a12 h.symm) a14 (fun h => a34 h.symm) (fun h => a13 h.symm) (hdeg _ hw1) hn3 hn2 hn1 hn4
          · by_cases a34 : G.Adj w3 w4
            · exact c4P hC8 hC hw2 hw3 hw1 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) (fun h => a13 h.symm) a14 (fun h => a24 h.symm) (fun h => a12 h.symm) (hdeg _ hw1) hn2 hn3 hn1 hn4
            · exact c4P hC8 hC hw2 hw3 hw4 hw1 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a34 (fun h => a14 h.symm) a12 a24 (hdeg _ hw4) hn2 hn3 hn4 hn1
        · by_cases a24 : G.Adj w2 w4
          · by_cases a34 : G.Adj w3 w4
            · exact c4P hC8 hC hw3 hw4 hw1 hw2 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) (fun h => a14 h.symm) a12 a23 (fun h => a13 h.symm) (hdeg _ hw1) hn3 hn4 hn1 hn2
            · exact c4F hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a14 h.symm) (by omega : 6 ≤ (extNbrs C U w1).card) (by omega : 6 ≤ (extNbrs C U w2).card) (by omega : 6 ≤ (extNbrs C U w3).card) (by omega : 6 ≤ (extNbrs C U w4).card)
          · by_cases a34 : G.Adj w3 w4
            · exact c4P hC8 hC hw3 hw4 hw1 hw2 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) (fun h => a14 h.symm) a12 a23 (fun h => a13 h.symm) (hdeg _ hw1) hn3 hn4 hn1 hn2
            · exact c4F hC8 hC hw1 hw2 hw3 hw4 (by simp [h12, h13, h14, h23, h24, h34, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h23, Ne.symm h24, Ne.symm h34]) a12 a23 a34 (fun h => a14 h.symm) (by omega : 6 ≤ (extNbrs C U w1).card) (by omega : 6 ≤ (extNbrs C U w2).card) (by omega : 6 ≤ (extNbrs C U w3).card) (by omega : 6 ≤ (extNbrs C U w4).card)

end
end K4D11
