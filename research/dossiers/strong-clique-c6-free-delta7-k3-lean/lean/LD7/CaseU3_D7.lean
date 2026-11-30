/-
  `LD7/CaseU3_D7.lean`: Barrier 4 (`|U| = 3`, `7 ≤ Δ`) full refutation (`PROOF_1D_D7.md` §5 Theorem D15).
-/

import LD7.CaseU3_TriFree_D7
import LD8.CaseU3_D8

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

/-- **Lemma D14b (`IsK2Join3K1`):** adds `{v₁, v₂}` to `U` and invokes `case_U_eq_5_d7_of_del0`. -/
theorem u3_k2_join_3k1_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg7 : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 3) (hdisj : Disjoint U C₀)
    (hall : ∀ e ∈ (edgeInducedGraph G S hS.1).edgeFinset, (∃ u ∈ U, u ∈ e) ∨ (∀ v ∈ e, v ∈ C₀))
    (hk2 : IsK2Join3K1 (edgeInducedGraph G S hS.1) C₀) :
    S.card ≤ 25 := by
  let H := edgeInducedGraph G S hS.1
  rcases hk2 with ⟨hcard7, v₁, hv1C, v₂, hv2C, x, hxC, y, hyC, z, hzC,
    hv12, hv1x, hv1y, hv1z, hv2x, hv2y, hv2z, hxy, hxz, hyz,
    e12, e1x, e1y, e1z, e2x, e2y, e2z⟩
  let E7 : Finset (Sym2 (C₀ : Set V)) :=
    {s(⟨v₁, hv1C⟩, ⟨v₂, hv2C⟩), s(⟨v₁, hv1C⟩, ⟨x, hxC⟩), s(⟨v₁, hv1C⟩, ⟨y, hyC⟩),
     s(⟨v₁, hv1C⟩, ⟨z, hzC⟩), s(⟨v₂, hv2C⟩, ⟨x, hxC⟩), s(⟨v₂, hv2C⟩, ⟨y, hyC⟩),
     s(⟨v₂, hv2C⟩, ⟨z, hzC⟩)}
  have hE7_sub : E7 ⊆ (H.induce (C₀ : Set V)).edgeFinset := fun e he => by
    simp only [E7, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [mem_edgeFinset, mem_edgeSet, induce_adj] <;> assumption
  have hE7_card : E7.card = 7 := by
    dsimp only [E7]
    rw [Finset.card_insert_of_notMem (by
        simp [Subtype.mk.injEq, hv12, hv12.symm, hv1x, hv1y, hv1z, hv2x, hv2y, hv2z]),
      Finset.card_insert_of_notMem (by
        simp [Subtype.mk.injEq, hv12, hv1x, hv1y, hv1z, hxy, hxz]),
      Finset.card_insert_of_notMem (by
        simp [Subtype.mk.injEq, hv12, hv1y, hv1z, hyz, hv2y.symm]),
      Finset.card_insert_of_notMem (by
        simp [Subtype.mk.injEq, hv12, hv1z, hv2z.symm]),
      Finset.card_insert_of_notMem (by
        simp [Subtype.mk.injEq, hv2x.symm, hxy, hxz]),
      Finset.card_pair (by simp [Subtype.mk.injEq, hv2y.symm, hyz])]
  have hE7_eq : E7 = (H.induce (C₀ : Set V)).edgeFinset :=
    Finset.eq_of_subset_of_card_le hE7_sub (by change (H.induce (C₀ : Set V)).edgeFinset.card = 7 at hcard7; rw [hcard7, hE7_card])
  let U' := insert v₁ (insert v₂ U)
  have hU'5 : U'.card = 5 := by
    have hv2U : v₂ ∉ U := Finset.disjoint_right.mp hdisj hv2C
    have hv1_n : v₁ ∉ insert v₂ U := fun h => (Finset.mem_insert.mp h).elim hv12 (Finset.disjoint_right.mp hdisj hv1C)
    rw [Finset.card_insert_of_notMem hv1_n, Finset.card_insert_of_notMem hv2U, hU]
  have hdel0 : (delGraph H U').edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ a b =>
    have hadj : H.Adj a.1 b.1 := (mem_edgeFinset.mp he).2.2
    have haU' : a.1 ∉ U' := by simpa using a.2
    have hbU' : b.1 ∉ U' := by simpa using b.2
    rcases hall s(a.1, b.1) (mem_edgeFinset.mpr hadj) with ⟨u, huU, hue⟩ | hC_ab
    · rw [Sym2.mem_iff] at hue
      rcases hue with rfl | rfl <;> [exact haU' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU));
        exact hbU' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU))]
    · have haC : a.1 ∈ C₀ := hC_ab a.1 (Sym2.mem_mk_left _ _)
      have hbC : b.1 ∈ C₀ := hC_ab b.1 (Sym2.mem_mk_right _ _)
      have hm : (s(⟨a.1, haC⟩, ⟨b.1, hbC⟩) : Sym2 (C₀ : Set V)) ∈ E7 := by
        rw [hE7_eq, mem_edgeFinset, mem_edgeSet, induce_adj]; exact hadj
      simp only [E7, Finset.mem_insert, Finset.mem_singleton] at hm
      have hsub_ex : ∀ {p q : V} {hp : p ∈ C₀} {hq : q ∈ C₀},
          (s(⟨a.1, haC⟩, ⟨b.1, hbC⟩) : Sym2 (C₀ : Set V)) = s(⟨p, hp⟩, ⟨q, hq⟩) →
          p = v₁ ∨ p = v₂ → False := fun {p q hp hq} h hp12 => by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨hap, _⟩ | ⟨_, hbp⟩
        · have h1 : a.1 = p := congrArg Subtype.val hap
          rcases hp12 with hp1 | hp2
          · exact haU' (h1 ▸ hp1 ▸ Finset.mem_insert_self _ _)
          · exact haU' (h1 ▸ hp2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · have h2 : b.1 = p := congrArg Subtype.val hbp
          rcases hp12 with hp1 | hp2
          · exact hbU' (h2 ▸ hp1 ▸ Finset.mem_insert_self _ _)
          · exact hbU' (h2 ▸ hp2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rcases hm with h | h | h | h | h | h | h
      · exact hsub_ex h (Or.inl rfl)
      · exact hsub_ex h (Or.inl rfl)
      · exact hsub_ex h (Or.inl rfl)
      · exact hsub_ex h (Or.inl rfl)
      · exact hsub_ex h (Or.inr rfl)
      · exact hsub_ex h (Or.inr rfl)
      · exact hsub_ex h (Or.inr rfl)
  have h25 := case_U_eq_5_d7_of_del0 G (by omega : 7 ≤ 7) hdeg7 hC6 hS hU'5 hdel0
  omega

/-- **Theorem D15 (`|U| = 3`, `PROOF_1D_D7.md` §5):** Full refutation of `|U| = 3` for `7 ≤ Δ`. -/
theorem case_U_eq_3_d7 {V : Type*} [Fintype V] (G : SimpleGraph V) {Δ : ℕ}
    (hΔ : 7 ≤ Δ) (hdeg : ∀ v : V, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 3)
    (hTB : U.card + compHalfSum (edgeInducedGraph G S hS.1) U ≤ 5) :
    S.card ≤ 5 * Δ - 10 := by
  by_cases hΔ8 : 8 ≤ Δ
  · exact case_U_eq_3_d8 G hΔ8 hdeg hC6 hS hU hTB
  · have hΔ7 : Δ = 7 := by omega
    subst hΔ7
    by_contra hgt
    have hS_lb : 26 ≤ S.card := by omega
    let H := edgeInducedGraph G S hS.1
    have hExt : IsExtR3Free H := extR3_forbidden_d7 G (by omega) hdeg hC6 hS (by omega)
    have hS_eq : S.card = H.edgeFinset.card := congrArg Finset.card (edgeInducedGraph_edgeFinset G S hS.1).symm
    have hsplit := card_edgeFinset_le_sum_deg_add_del H U
    have hsum_deg : ∑ x ∈ U, H.degree x ≤ 21 := by
      calc ∑ x ∈ U, H.degree x ≤ ∑ _x ∈ U, 7 :=
            Finset.sum_le_sum fun x _ => (edgeInducedGraph_degree_le G S hS.1 x).trans (hdeg x)
        _ = U.card * 7 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 21 := by rw [hU]
    have hdel5 : 5 ≤ (delGraph H U).edgeFinset.card := by omega
    by_cases hdel7 : 7 ≤ (delGraph H U).edgeFinset.card
    · obtain ⟨C₀, hdisj, hC₀5, h7, hdel_eq, hall⟩ := exists_unique_comp_five_of_del_ge7 hS hU hTB hdel7
      rcases classify_five_vert_ge7_edges H hC₀5 h7 with hk4 | hk2 | hf1 | hf2
      · exact u3_k4_pendant_d7 G hdeg hC6 hS hU hdisj hC₀5 hS_lb hdel_eq hk4
      · have h25 := u3_k2_join_3k1_d7 G hdeg hC6 hS hU hdisj hall hk2; omega
      · exact (hExt C₀ hC₀5).2.1 hf1
      · exact (hExt C₀ hC₀5).2.2 hf2
    · have hdel6 : (delGraph H U).edgeFinset.card ≤ 6 := by omega
      by_cases hexK3 : ∃ x y z : V, x ∉ U ∧ y ∉ U ∧ z ∉ U ∧ H.Adj x y ∧ H.Adj y z ∧ H.Adj x z
      · obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hxz⟩ := hexK3
        let T₀ : Finset V := {x, y, z}
        have hdisj_T : Disjoint U T₀ := Finset.disjoint_left.mpr fun u huU huT => by
          simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at huT
          rcases huT with rfl | rfl | rfl <;> contradiction
        have hT0 : T₀.card = 3 := by
          dsimp only [T₀]
          rw [Finset.card_insert_of_notMem (by simp [H.ne_of_adj hxy, H.ne_of_adj hxz]),
            Finset.card_pair (H.ne_of_adj hyz)]
        have hT0_adj : ∀ a ∈ T₀, ∀ b ∈ T₀, a ≠ b → H.Adj a b := fun a ha b hb hab => by
          simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
          all_goals first | exact absurd rfl hab | exact hxy | exact hxy.symm | exact hyz | exact hyz.symm | exact hxz | exact hxz.symm
        exact u3_k3_sub_contra_d7 G hdeg hC6 hS hU hdisj_T hT0 hT0_adj hS_lb hdel6
      · push Not at hexK3
        have h25 := u3_trifree_d7 G hdeg hC6 hS hU hTB hexK3
        omega

end LD7