/-
  `LD7/CaseU4_P3_D7.lean`: Barrier 5 (`|U| = 4`, `Δ = 7`, non-`K₃`) dispatcher combining
  `compHalfSum = 0`, `eC₀ ≤ 1` (`CaseU4_K2_D7`), and `eC₀ = 2` (`P₃` via `U4P3Ctx` + 9 `FourVertClass`).
-/

import LD7.CaseU4_P3_Dense
import LD7.CaseU4_P3_K2_2K1
import LD7.CaseU4_K2_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma u4_eC0_le1_finish {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hdeg : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU : U.card = 4) (hdisj : Disjoint U C₀) (hC_le2 : C₀.card ≤ 2)
    (hdel : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
      ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card)
    (heC_le1 : ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ≤ 1)
    (hC0_edge : ∀ y ∈ U, ∀ c₁ ∈ C₀, G.Adj y c₁ →
      ∃ c₂ ∈ C₀, c₁ ≠ c₂ ∧ (edgeInducedGraph G S hS.1).Adj c₁ c₂) :
    S.card ≤ 25 := by
  by_contra hgt
  obtain ⟨_, _, hH_acct, hm_le, hS_eq⟩ :=
    k3_u4_accounting hdeg hS hU hdisj (hC_le2.trans (by decide)) hdel
  dsimp only at hH_acct hm_le hS_eq
  let I₀ : Finset V := (Finset.univ \ U) \ C₀
  have hU_I : Disjoint U I₀ := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 hx
  have hC_I : Disjoint C₀ I₀ := Finset.disjoint_left.mpr fun _ hx hy =>
    (Finset.mem_sdiff.mp hy).2 hx
  let rxC₀ : V → ℕ := fun x =>
    ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ C₀).card
  let rxI₀ : V → ℕ := fun x =>
    ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card
  let ex : V → ℕ := fun x => 7 - G.degree x + rxC₀ x + rxI₀ x
  have hH_acct' : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x = 7 + rxC₀ x := hH_acct
  have hm_le' : ((edgeInducedGraph G S hS.1).induce (U : Set V)).edgeFinset.card ≤
      (G.induce (U : Set V)).edgeFinset.card := hm_le
  have hS_eq' : S.card + (G.induce (U : Set V)).edgeFinset.card +
      ((G.induce (U : Set V)).edgeFinset.card - ((edgeInducedGraph G S hS.1).induce (U : Set V)).edgeFinset.card) +
      ∑ x ∈ U, ex x = 4 * 7 + ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card := hS_eq
  have hex_tot : (G.induce (U : Set V)).edgeFinset.card + ∑ x ∈ U, ex x ≤ 3 := by omega
  have hrx_le : ∀ x ∈ U, rxC₀ x ≤ (G.neighborFinset x ∩ C₀).card ∧
      rxC₀ x + ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x :=
    fun x _ => ⟨by
      dsimp only [rxC₀]
      exact Finset.card_le_card fun z hz =>
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1, (Finset.mem_inter.mp hz).2⟩,
      by dsimp only [ex, rxI₀]; omega⟩
  exact u4_eC0_le1_d7 hdeg hC6 hS hdisj hU_I hC_I hU hC_le2 hC0_edge hrx_le hH_acct' hex_tot

private lemma eC0_pair_card_one {V : Type*} [Fintype V] (H : SimpleGraph V) {C₀ : Finset V}
    (hC1 : (H.induce (C₀ : Set V)).edgeFinset.card = 1) :
    ∃ p q : V, p ∈ C₀ ∧ q ∈ C₀ ∧ p ≠ q ∧ H.Adj p q ∧
      (H.induce (({p, q} : Finset V) : Set V)).edgeFinset.card = 1 := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (H.induce (C₀ : Set V)).edgeFinset.card)
  induction e using Sym2.ind with
  | _ x y =>
  have hxyH : H.Adj x.1 y.1 := (H.induce (C₀ : Set V)).mem_edgeSet.mp
    ((H.induce (C₀ : Set V)).mem_edgeFinset.mp he)
  let p : V := x.1; let q : V := y.1
  have hpC : p ∈ C₀ := x.2; have hqC : q ∈ C₀ := y.2
  have hpq : p ≠ q := H.ne_of_adj hxyH
  have hpqH : H.Adj p q := hxyH
  let C' : Finset V := {p, q}
  have he_eq : (H.induce (C' : Set V)).edgeFinset =
      {s(⟨p, by simp [C']⟩, ⟨q, by simp [C']⟩)} := by
    ext e'
    induction e' using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        Finset.mem_singleton, Sym2.eq_iff]
      constructor
      · intro huv
        have hu : u.1 = p ∨ u.1 = q := by simpa [C'] using u.2
        have hv : v.1 = p ∨ v.1 = q := by simpa [C'] using v.2
        rcases hu with hup | huq <;> rcases hv with hvp | hvq
        · exact False.elim (H.loopless.irrefl _ (by rw [hup, hvp] at huv; exact huv))
        · exact Or.inl ⟨Subtype.ext hup, Subtype.ext hvq⟩
        · exact Or.inr ⟨Subtype.ext huq, Subtype.ext hvp⟩
        · exact False.elim (H.loopless.irrefl _ (by rw [huq, hvq] at huv; exact huv))
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [Subtype.ext_iff.mp h1, Subtype.ext_iff.mp h2]; exact hpqH
        · rw [Subtype.ext_iff.mp h1, Subtype.ext_iff.mp h2]; exact hpqH.symm
  have hcard : (H.induce (C' : Set V)).edgeFinset.card = 1 := by rw [he_eq]; simp
  exact ⟨p, q, hpC, hqC, hpq, hpqH, hcard⟩

/-- Closure of `|U| = 4` at `Δ = 7` when `compHalfSum = 0` or `compHalfSum = 1` with `|E(H[C₀])| ≤ 2`. -/
theorem case_U_eq_4_eC0_le_two_d7 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, G.degree v ≤ 7) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U : Finset V} (hU : U.card = 4) (_hcomp : compHalfSum (edgeInducedGraph G S hS.1) U ≤ 1)
    (hnot_k3 : compHalfSum (edgeInducedGraph G S hS.1) U = 0 ∨
      ∃ C₀ : Finset V, Disjoint U C₀ ∧ C₀.card ≤ 3 ∧
        (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
          ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ∧
        ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ≤ 2) :
    S.card ≤ 25 := by
  have hC_empty : ((edgeInducedGraph G S hS.1).induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e _ => by
      induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x.1 x.2)
  rcases hnot_k3 with h0 | ⟨C₀, hdisj, hC_le3, hdel, he_le2⟩
  · have hdel0 := delGraph_edges_zero_of_compHalfSum_zero (edgeInducedGraph G S hS.1) U h0
    exact u4_eC0_le1_finish hdeg hC6 hS hU (Finset.disjoint_empty_right U) (by simp)
      (by rw [hdel0, hC_empty]) (by rw [hC_empty]; omega)
      (fun _ _ c₁ hc1 => absurd hc1 (Finset.notMem_empty c₁))
  · by_cases he0 : ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card = 0
    · exact u4_eC0_le1_finish hdeg hC6 hS hU (Finset.disjoint_empty_right U) (by simp)
        (by rw [hdel, he0, hC_empty]) (by rw [hC_empty]; omega)
        (fun _ _ c₁ hc1 => absurd hc1 (Finset.notMem_empty c₁))
    · by_cases he1 : ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card = 1
      · obtain ⟨p, q, hpC, hqC, hpq, hpqH, hcard1⟩ :=
          eC0_pair_card_one (edgeInducedGraph G S hS.1) he1
        let C' : Finset V := {p, q}
        have hC'_sub : C' ⊆ C₀ := fun x hx => by
          simp only [C', Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hdisj' : Disjoint U C' := Finset.disjoint_of_subset_right hC'_sub hdisj
        exact u4_eC0_le1_finish hdeg hC6 hS hU hdisj' Finset.card_le_two
          (by rw [hdel, he1, hcard1]) (by rw [hcard1])
          (fun _ _ c₁ hc1 _ => by
            simp only [C', Finset.mem_insert, Finset.mem_singleton] at hc1
            rcases hc1 with rfl | rfl
            · exact ⟨q, by simp [C'], hpq, hpqH⟩
            · exact ⟨p, by simp [C'], hpq.symm, hpqH.symm⟩)
      · by_contra hgt
        obtain ⟨p, q, r, hpq, hpr, hqr, hC_eq, hpqH, hqrH⟩ :=
          exists_p3_of_card_le_three_edges_ge_two_ld8 (edgeInducedGraph G S hS.1) hC_le3 (by omega)
        obtain ⟨hcx_le, _, h_acct, _, hsum⟩ := k3_u4_accounting hdeg hS hU hdisj hC_le3 hdel
        dsimp only at hcx_le h_acct hsum
        let I₀ : Finset V := (Finset.univ \ U) \ C₀
        let rxC₀ : V → ℕ := fun x =>
          ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ C₀).card
        let rxI₀ : V → ℕ := fun x =>
          ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card
        let ex : V → ℕ := fun x => 7 - G.degree x + rxC₀ x + rxI₀ x
        have h_acct' : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
            (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x = 7 + rxC₀ x := h_acct
        have hsum' : S.card + (G.induce (U : Set V)).edgeFinset.card +
            ((G.induce (U : Set V)).edgeFinset.card - ((edgeInducedGraph G S hS.1).induce (U : Set V)).edgeFinset.card) +
            ∑ x ∈ U, ex x = 4 * 7 + ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card := hsum
        have hrx_le : ∀ x ∈ U, rxC₀ x ≤ (G.neighborFinset x ∩ C₀).card ∧
            rxC₀ x + ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x :=
          fun x _ => ⟨by
            dsimp only [rxC₀]
            exact Finset.card_le_card fun z hz =>
              Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_inter.mp hz).1).1, (Finset.mem_inter.mp hz).2⟩,
            by dsimp only [ex, rxI₀]; omega⟩
        let ctx : U4P3Ctx G :=
          { hdeg7 := hdeg
            hC6 := hC6
            S := S
            hS := hS
            U := U
            C₀ := C₀
            I₀ := I₀
            p := p
            q := q
            r := r
            hU_card := hU
            hpq := hpq
            hpr := hpr
            hqr := hqr
            hC_eq := hC_eq
            hpqH := hpqH
            hqrH := hqrH
            hdisj_UC := hdisj
            hI₀ := rfl
            ex := ex
            rxC₀ := rxC₀
            hrx_le := hrx_le
            hcx_le := hcx_le
            h_acct := h_acct'
            h_ex_sum := by omega }
        rcases classify_four_vert_le4 G ctx.hU_card (by have := ctx.h_ex_sum; omega) with
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, hn_ab, hn_ac, hn_ad, hn_bc, hn_bd, hn_cd⟩ |
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, he_ab, hn_ac, hn_ad, hn_bc, hn_bd, hn_cd⟩ |
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, he_ab, he_cd, hn_ac, hn_ad, hn_bc, hn_bd⟩ |
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, he_ab, he_bc, hn_ac, hn_ad, hn_bd, hn_cd⟩ |
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, he_ab, he_bc, he_cd, hn_ac, hn_ad, hn_bd⟩ |
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, he_ab, he_ac, he_bc, hn_ad, hn_bd, hn_cd⟩ |
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, he_ab, he_ac, he_ad, hn_bc, hn_bd, hn_cd⟩ |
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, he_ab, he_bc, he_cd, he_ad, hn_ac, hn_bd⟩ |
          ⟨a, b, c, d, hU', hab, hac, had, hbc, hbd, hcd, he_ab, he_ac, he_bc, he_ad, hn_bd, hn_cd⟩
        · exact u4_4k1_p3_d7 ctx hU' hab hac had hbc hbd hcd hn_ab hn_ac hn_ad hn_bc hn_bd hn_cd
        · exact u4_p3_k2_2k1_d7 ctx hU' hab hac had hbc hbd hcd he_ab hn_ac hn_ad hn_bc hn_bd hn_cd
        · exact u4_p3_2k2_d7 ctx hU' hab hac had hbc hbd hcd he_ab he_cd hn_ac hn_ad hn_bc hn_bd
        · exact u4_p3_p3_k1_d7 ctx hU' hab hac had hbc hbd hcd he_ab he_bc hn_ac hn_ad hn_bd hn_cd
        · exact u4_p3_p4_d7 ctx hU' hab hac had hbc hbd hcd he_ab he_bc he_cd hn_ac hn_ad hn_bd
        · exact u4_p3_k3_k1_d7 ctx hU' hab hac had hbc hbd hcd he_ab he_ac he_bc hn_ad hn_bd hn_cd
        · exact u4_p3_k13_d7 ctx hU' hab hac had hbc hbd hcd he_ab he_ac he_ad hn_bc hn_bd hn_cd
        · exact u4_p3_c4_d7 ctx hU' hab hac had hbc hbd hcd he_ab he_bc he_cd he_ad hn_ac hn_bd
        · exact u4_p3_paw_d7 ctx hU' hab hac had hbc hbd hcd he_ab he_ac he_bc he_ad hn_bd hn_cd

end LD7