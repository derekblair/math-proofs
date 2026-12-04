/-
  `LD8/CaseU4_Algebra_D8.lean`: Barrier 4 (`|U| = 4`, non-`K₃` remainder `eC₀ ≤ 2`)
  algebraic + `P₃ + u` + `C₆` elimination at `8 ≤ Δ` (`PROOF_1C_D8.md` §4, Lemma C14).
  Does NOT import `LD10.CaseU4_K3` (`CRITIQUE_1C.md` `MAJOR-1`).
-/

import LD8.CaseU4_K2_2K1_D8

namespace LD8

open scoped Classical
open SimpleGraph CCKP43 LD3 LD10

private lemma quad_perm2 {V : Type*} {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d}) :
    U = {b, a, c, d} := by
  rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩

private lemma quad_perm3 {V : Type*} {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d}) :
    U = {c, a, b, d} := by
  rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩

private lemma quad_perm4 {V : Type*} {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d}) :
    U = {d, a, b, c} := by
  rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩

private lemma quad_perm34 {V : Type*} {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d}) :
    U = {a, b, d, c} := by
  rw [hU]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩

private lemma quad_perm2_34 {V : Type*} {U : Finset V} {a b c d : V} (hU : U = {a, b, c, d}) :
    U = {b, a, d, c} :=
  quad_perm34 (quad_perm2 hU)

private lemma u4_p3u_elim {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 8 ≤ Δ) (hC6 : IsC6Free G) {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U I₀ C₀ : Finset V} (hdisj_UI : Disjoint U I₀)
    {ex rxC₀ : V → ℕ}
    (hcx_le : ∀ x ∈ U, (G.neighborFinset x ∩ C₀).card ≤ 3)
    (h_acct : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x = Δ + rxC₀ x)
    (h_ex_sum : Δ + (G.induce (U : Set V)).edgeFinset.card + ∑ x ∈ U, ex x ≤ 11)
    {u a w b : V} (hu : u ∈ U) (ha : a ∈ U) (hw : w ∈ U) (hb : b ∈ U)
    (hua : u ≠ a) (huw : u ≠ w) (hub : u ≠ b) (haw : a ≠ w) (hab : a ≠ b) (hwb : w ≠ b)
    (hU : U = {u, a, w, b})
    (h_aw : G.Adj a w) (h_wb : G.Adj w b) (hn_ua : ¬G.Adj u a) (hn_ub : ¬G.Adj u b) : False := by
  have heGU := quad_edge_formula_ld8 G hU hua huw hub haw hab hwb
  have hdx_u : (G.neighborFinset u ∩ U).card ≤ 1 := by
    rw [hU, card_nbr_quad_ld8 G hua huw hub haw hab hwb]
    simp only [hn_ua, hn_ub, ↓reduceIte]; split_ifs <;> omega
  have hdx_a : (G.neighborFinset a ∩ U).card ≤ 2 := by
    rw [quad_perm2 hU, card_nbr_quad_ld8 G hua.symm haw hab huw hub hwb]
    have ha' : ¬G.Adj a u := fun h => hn_ua h.symm
    simp only [ha', ↓reduceIte]; split_ifs <;> omega
  have hdx_b : (G.neighborFinset b ∩ U).card ≤ 2 := by
    rw [quad_perm4 hU, card_nbr_quad_ld8 G hub.symm hab.symm hwb.symm hua huw haw]
    have hb' : ¬G.Adj b u := fun h => hn_ub h.symm
    simp only [hb', ↓reduceIte]; split_ifs <;> omega
  have hex_quad := sum_quad_eq_ld8 ex hU hua huw hub haw hab hwb
  have h_ex_2 : ∀ x ∈ ({u, a, b} : Finset V), (G.neighborFinset x ∩ U).card + ex x ≤ 2 := by
    by_cases h3 : G.Adj a b ∨ G.Adj u w
    · have hge3 : 3 ≤ (G.induce (U : Set V)).edgeFinset.card := by
        rw [heGU]; rcases h3 with h | h <;> simp only [h_aw, h_wb, h, ↓reduceIte] <;> split_ifs <;> omega
      have h_ex0 : ex u = 0 ∧ ex a = 0 ∧ ex b = 0 := by omega
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> omega
    · push Not at h3
      have hge2 : 2 ≤ (G.induce (U : Set V)).edgeFinset.card := by
        rw [heGU]; simp only [h_aw, h_wb, ↓reduceIte]; split_ifs <;> omega
      have hdx_a1 : (G.neighborFinset a ∩ U).card ≤ 1 := by
        rw [quad_perm2 hU, card_nbr_quad_ld8 G hua.symm haw hab huw hub hwb]
        have ha' : ¬G.Adj a u := fun h => hn_ua h.symm
        simp only [ha', h_aw, h3.1, ↓reduceIte]; omega
      have hdx_b1 : (G.neighborFinset b ∩ U).card ≤ 1 := by
        rw [quad_perm4 hU, card_nbr_quad_ld8 G hub.symm hab.symm hwb.symm hua huw haw]
        have hb' : ¬G.Adj b u := fun h => hn_ub h.symm
        have hba : ¬G.Adj b a := fun h => h3.1 h.symm
        have hbw : G.Adj b w := h_wb.symm
        simp only [hb', hba, hbw, ↓reduceIte]; omega
      have h_ex1 : ex u ≤ 1 ∧ ex a ≤ 1 ∧ ex b ≤ 1 := by omega
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  have h1u := h_ex_2 u (by simp); have hcx_u := hcx_le u hu
  have h1a := h_ex_2 a (by simp); have hcx_a := hcx_le a ha
  have h1b := h_ex_2 b (by simp); have hcx_b := hcx_le b hb
  let g : V → ℕ := fun x => (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x
  have hN : ∀ x ∈ U, Δ ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card + g x := fun x hx => by
    have hax := h_acct x hx; dsimp only [g]; omega
  exact p3_plus_u_trigger hC6 hS hdisj_UI hN hu ha hw hb hua huw hub haw hab hwb
    h_aw h_wb hn_ua hn_ub (by dsimp only [g]; omega) (by dsimp only [g]; omega)

theorem u4_algebraic_d8_core {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 8 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU_card : U.card = 4) (hdisj : Disjoint U C₀) (hC_le3 : C₀.card ≤ 3)
    (hdel : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
      ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card)
    (heC_le2 : ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ≤ 2)
    (hC_three_edges : C₀.card = 3 → 2 ≤ ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card) :
    S.card ≤ 5 * Δ - 10 := by
  by_contra h_gt
  have hS_lb : 5 * Δ - 9 ≤ S.card := by omega
  obtain ⟨hcx_le, hG_acct, hH_acct, hm_le, hS_eq⟩ :=
    k3_u4_accounting hdeg hS hU_card hdisj hC_le3 hdel
  dsimp only at hcx_le hG_acct hH_acct hm_le hS_eq
  let I₀ := (Finset.univ \ U) \ C₀
  have hU_I : Disjoint U I₀ := Finset.disjoint_left.mpr fun x hx hI => by
    simp only [I₀, Finset.mem_sdiff] at hI; exact hI.1.2 hx
  have hC_I : Disjoint C₀ I₀ := Finset.disjoint_left.mpr fun x hx hI => by
    simp only [I₀, Finset.mem_sdiff] at hI; exact hI.2 hx
  let rxC₀ : V → ℕ := fun x => (G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x ∩ C₀).card
  let rxI₀ : V → ℕ := fun x => (G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card
  let ex : V → ℕ := fun x => Δ - G.degree x + rxC₀ x + rxI₀ x
  have hG_acct' : ∀ x ∈ U, (G.neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card ≤ Δ := hG_acct
  have hH_acct' : ∀ x ∈ U, ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card +
      (G.neighborFinset x ∩ U).card + (G.neighborFinset x ∩ C₀).card + ex x = Δ + rxC₀ x := hH_acct
  have hm_le' : ((edgeInducedGraph G S hS.1).induce (U : Set V)).edgeFinset.card ≤
      (G.induce (U : Set V)).edgeFinset.card := hm_le
  have hS_eq' : S.card + (G.induce (U : Set V)).edgeFinset.card +
      ((G.induce (U : Set V)).edgeFinset.card - ((edgeInducedGraph G S hS.1).induce (U : Set V)).edgeFinset.card) +
      ∑ x ∈ U, ex x = 4 * Δ + ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card := hS_eq
  have hrx_le : ∀ x ∈ U, ((G.neighborFinset x \ (edgeInducedGraph G S hS.1).neighborFinset x) ∩ I₀).card ≤ ex x :=
    fun x _ => by dsimp only [ex, rxI₀]; omega
  have hex_tot : Δ + (G.induce (U : Set V)).edgeFinset.card + ∑ x ∈ U, ex x ≤
      9 + ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card := by omega
  have hex_tot11 : Δ + (G.induce (U : Set V)).edgeFinset.card + ∑ x ∈ U, ex x ≤ 11 := by omega
  have hC_p3_cond : C₀.card = 3 →
      ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧
        (edgeInducedGraph G S hS.1).Adj p q ∧ (edgeInducedGraph G S hS.1).Adj q r := fun h3 =>
    exists_p3_of_card_le_three_edges_ge_two_ld8 (edgeInducedGraph G S hS.1) hC_le3 (hC_three_edges h3)
  have hC_p3_all : ∀ {a b c d : V}, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
      ((G.neighborFinset a ∩ C₀).card = 3 ∨ (G.neighborFinset b ∩ C₀).card = 3 ∨
        (G.neighborFinset c ∩ C₀).card = 3 ∨ (G.neighborFinset d ∩ C₀).card = 3 ∨
        2 ≤ ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card) →
      ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧
        (edgeInducedGraph G S hS.1).Adj p q ∧ (edgeInducedGraph G S hS.1).Adj q r := fun {a b c d} _ _ _ _ h => by
    rcases h with h1 | h1 | h1 | h1 | h1
    · have := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset a ∩ C₀ ⊆ C₀)
      exact hC_p3_cond (by omega)
    · have := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset b ∩ C₀ ⊆ C₀)
      exact hC_p3_cond (by omega)
    · have := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset c ∩ C₀ ⊆ C₀)
      exact hC_p3_cond (by omega)
    · have := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset d ∩ C₀ ⊆ C₀)
      exact hC_p3_cond (by omega)
    · exact exists_p3_of_card_le_three_edges_ge_two_ld8 (edgeInducedGraph G S hS.1) hC_le3 h1
  obtain ⟨v₁, hv1⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  have hc1 : (U.erase v₁).card = 3 := by rw [Finset.card_erase_of_mem hv1, hU_card]
  obtain ⟨v₂, hv2'⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase v₁).card)
  have h21 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv2').1
  have hv2 : v₂ ∈ U := (Finset.mem_erase.mp hv2').2
  have hc2 : ((U.erase v₁).erase v₂).card = 2 := by rw [Finset.card_erase_of_mem hv2', hc1]
  obtain ⟨v₃, hv3'⟩ := Finset.card_pos.mp (by omega : 0 < ((U.erase v₁).erase v₂).card)
  have h32 : v₃ ≠ v₂ := (Finset.mem_erase.mp hv3').1
  have h31 : v₃ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3').2).1
  have hv3 : v₃ ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hv3').2).2
  have hc3 : (((U.erase v₁).erase v₂).erase v₃).card = 1 := by rw [Finset.card_erase_of_mem hv3', hc2]
  obtain ⟨v₄, hv4'⟩ := Finset.card_pos.mp (by omega : 0 < (((U.erase v₁).erase v₂).erase v₃).card)
  have h43 : v₄ ≠ v₃ := (Finset.mem_erase.mp hv4').1
  have hv4'' := (Finset.mem_erase.mp hv4').2
  have h42 : v₄ ≠ v₂ := (Finset.mem_erase.mp hv4'').1
  have h41 : v₄ ≠ v₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4'').2).1
  have hv4 : v₄ ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hv4'').2).2
  have hU_eq : U = {v₁, v₂, v₃, v₄} := by
    have hsub : ({v₁, v₂, v₃, v₄} : Finset V) ⊆ U := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({v₁, v₂, v₃, v₄} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h21.symm, h31.symm, h41.symm]),
        Finset.card_insert_of_notMem (by simp [h32.symm, h42.symm]),
        Finset.card_pair h43.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard4, hU_card])).symm
  have hp3u : ∀ {u a w b : V}, u ∈ U → a ∈ U → w ∈ U → b ∈ U →
      u ≠ a → u ≠ w → u ≠ b → a ≠ w → a ≠ b → w ≠ b → U = {u, a, w, b} →
      G.Adj a w → G.Adj w b → ¬G.Adj u a → ¬G.Adj u b → False :=
    fun hu ha hw hb hua huw hub haw hab hwb hU' haw_e hwb_e hnua hnub =>
    u4_p3u_elim hΔ hC6 hS hU_I hcx_le hH_acct' hex_tot11 hu ha hw hb hua huw hub haw hab hwb hU'
      haw_e hwb_e hnua hnub
  have hp4_go : ∀ {a b c d : V}, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → U = {a, b, c, d} →
      G.Adj a b → G.Adj b c → G.Adj c d → ¬G.Adj a c → ¬G.Adj a d → ¬G.Adj b d → False :=
    fun {a b c d} ha hb hc hd hab hac had hbc hbd hcd hU' eab ebc ecd hnac hnad hnbd => by
    have heGU := quad_edge_formula_ld8 G hU' hab hac had hbc hbd hcd
    have hge3 : 3 ≤ (G.induce (U : Set V)).edgeFinset.card := by
      rw [heGU]; simp only [eab, ebc, ecd, ↓reduceIte]; omega
    have h_ex0 : ex a = 0 ∧ ex b = 0 ∧ ex c = 0 ∧ ex d = 0 := by
      have := sum_quad_eq_ld8 ex hU' hab hac had hbc hbd hcd; omega
    have ha_dx : (G.neighborFinset a ∩ U).card = 1 := by
      rw [hU', card_nbr_quad_ld8 G hab hac had hbc hbd hcd]
      simp only [eab, hnac, hnad, ↓reduceIte]
    have hb_dx : (G.neighborFinset b ∩ U).card = 2 := by
      rw [quad_perm2 hU', card_nbr_quad_ld8 G hab.symm hbc hbd hac had hcd]
      simp only [eab.symm, ebc, hnbd, ↓reduceIte]
    have hc_dx : (G.neighborFinset c ∩ U).card = 2 := by
      rw [quad_perm3 hU', card_nbr_quad_ld8 G hac.symm hbc.symm hcd hab had hbd]
      have hca : ¬G.Adj c a := fun h => hnac h.symm
      simp only [hca, ebc.symm, ecd, ↓reduceIte]
    have hd_dx : (G.neighborFinset d ∩ U).card = 1 := by
      rw [quad_perm4 hU', card_nbr_quad_ld8 G had.symm hbd.symm hcd.symm hab hac hbc]
      have hda : ¬G.Adj d a := fun h => hnad h.symm
      have hdb : ¬G.Adj d b := fun h => hnbd h.symm
      simp only [hda, hdb, ecd.symm, ↓reduceIte]
    have h1a := hH_acct' a ha; have hcxa := hcx_le a ha
    have h1b := hH_acct' b hb; have hcxb := hcx_le b hb
    have h1c := hH_acct' c hc; have hcxc := hcx_le c hc
    have h1d := hH_acct' d hd; have hcxd := hcx_le d hd
    exact u4_p4_contra hC6 hS hU_I ha hb hc hd hab hac had hbc hbd hcd eab ecd hnac hnbd
      (by omega) (by omega) (by omega) (by omega)
  have with_edge : ∀ {a b c d : V}, a ∈ U → b ∈ U → c ∈ U → d ∈ U →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → U = {a, b, c, d} → G.Adj a b → False :=
    fun {a b c d} ha hb hc hd hab hac had hbc hbd hcd hU' eab => by
    have heGU := quad_edge_formula_ld8 G hU' hab hac had hbc hbd hcd
    have hex_s := sum_quad_eq_ld8 ex hU' hab hac had hbc hbd hcd
    by_cases hcd_e : G.Adj c d
    · by_cases h4 : G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d
      · rcases h4 with hac_e | had_e | hbc_e | hbd_e
        · have he0 : ¬G.Adj a d ∧ ¬G.Adj b c ∧ ¬G.Adj b d := by
            rw [heGU] at hex_tot11; simp only [eab, hcd_e, hac_e, ↓reduceIte] at hex_tot11
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte] at hex_tot11 <;> split_ifs at hex_tot11 <;> omega
          exact hp4_go hb ha hc hd hab.symm hbc hbd hac had hcd (quad_perm2 hU') eab.symm hac_e hcd_e
            he0.2.1 he0.2.2 he0.1
        · have he0 : ¬G.Adj a c ∧ ¬G.Adj b c ∧ ¬G.Adj b d := by
            rw [heGU] at hex_tot11; simp only [eab, hcd_e, had_e, ↓reduceIte] at hex_tot11
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte] at hex_tot11 <;> split_ifs at hex_tot11 <;> omega
          exact hp4_go hb ha hd hc hab.symm hbd hbc had hac hcd.symm (quad_perm2_34 hU') eab.symm had_e hcd_e.symm
            he0.2.2 he0.2.1 he0.1
        · have he0 : ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b d := by
            rw [heGU] at hex_tot11; simp only [eab, hcd_e, hbc_e, ↓reduceIte] at hex_tot11
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte] at hex_tot11 <;> split_ifs at hex_tot11 <;> omega
          exact hp4_go ha hb hc hd hab hac had hbc hbd hcd hU' eab hbc_e hcd_e he0.1 he0.2.1 he0.2.2
        · have he0 : ¬G.Adj a c ∧ ¬G.Adj a d ∧ ¬G.Adj b c := by
            rw [heGU] at hex_tot11; simp only [eab, hcd_e, hbd_e, ↓reduceIte] at hex_tot11
            refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte] at hex_tot11 <;> split_ifs at hex_tot11 <;> omega
          exact hp4_go ha hb hd hc hab had hac hbd hbc hcd.symm (quad_perm34 hU') eab hbd_e hcd_e.symm
            he0.2.1 he0.1 he0.2.2
      · push Not at h4
        have hge2 : 2 ≤ (G.induce (U : Set V)).edgeFinset.card := by
          rw [heGU]; simp only [eab, hcd_e, ↓reduceIte]; split_ifs <;> omega
        have ha_dx : (G.neighborFinset a ∩ U).card = 1 := by
          rw [hU', card_nbr_quad_ld8 G hab hac had hbc hbd hcd]; simp only [eab, h4.1, h4.2.1, ↓reduceIte]
        have hb_dx : (G.neighborFinset b ∩ U).card = 1 := by
          rw [quad_perm2 hU', card_nbr_quad_ld8 G hab.symm hbc hbd hac had hcd]
          simp only [eab.symm, h4.2.2.1, h4.2.2.2, ↓reduceIte]
        have hc_dx : (G.neighborFinset c ∩ U).card = 1 := by
          rw [quad_perm3 hU', card_nbr_quad_ld8 G hac.symm hbc.symm hcd hab had hbd]
          have hca : ¬G.Adj c a := fun h => h4.1 h.symm
          have hcb : ¬G.Adj c b := fun h => h4.2.2.1 h.symm
          simp only [hca, hcb, hcd_e, ↓reduceIte]
        have hd_dx : (G.neighborFinset d ∩ U).card = 1 := by
          rw [quad_perm4 hU', card_nbr_quad_ld8 G had.symm hbd.symm hcd.symm hab hac hbc]
          have hda : ¬G.Adj d a := fun h => h4.2.1 h.symm
          have hdb : ¬G.Adj d b := fun h => h4.2.2.2 h.symm
          simp only [hda, hdb, hcd_e.symm, ↓reduceIte]
        have h1a := hH_acct' a ha; have hcxa := hcx_le a ha
        have h1b := hH_acct' b hb; have hcxb := hcx_le b hb
        have h1c := hH_acct' c hc; have hcxc := hcx_le c hc
        have h1d := hH_acct' d hd; have hcxd := hcx_le d hd
        have hlb : ∀ x ∈ U, 4 - ex x ≤ ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card := fun x hx => by
          simp only [hU', Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> omega
        exact u4_2k2_contra hC6 hS hU_I ha hb hc hd hab hac had hbc hbd hcd eab hcd_e h4.2.1 h4.2.2.1
          (by omega) hlb
    · by_cases h4 : G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d
      · have no_cd_bridge : ∀ {x y z w : V}, x ∈ U → y ∈ U → z ∈ U → w ∈ U →
            x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w → U = {x, y, z, w} →
            G.Adj x y → G.Adj y z → ¬G.Adj z w → False :=
          fun {x y z w} hx hy hz hw hxy hxz hxw hyz hyw hzw hU'' exy eyz hnzw => by
          by_cases hxw_e : G.Adj x w
          · have heGU' := quad_edge_formula_ld8 G hU'' hxy hxz hxw hyz hyw hzw
            have he0 : ¬G.Adj x z ∧ ¬G.Adj y w := by
              rw [heGU'] at hex_tot11; simp only [exy, eyz, hxw_e, ↓reduceIte] at hex_tot11
              refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [h, ↓reduceIte] at hex_tot11 <;> split_ifs at hex_tot11 <;> omega
            exact hp4_go hw hx hy hz hxw.symm hyw.symm hzw.symm hxy hxz hyz (quad_perm4 hU'')
              hxw_e.symm exy eyz (fun h => he0.2 h.symm) (fun h => hnzw h.symm) he0.1
          · exact hp3u hw hx hy hz hxw.symm hyw.symm hzw.symm hxy hxz hyz (quad_perm4 hU'')
              exy eyz (fun h => hxw_e h.symm) (fun h => hnzw h.symm)
        rcases h4 with hac_e | had_e | hbc_e | hbd_e
        · exact no_cd_bridge hb ha hc hd hab.symm hbc hbd hac had hcd (quad_perm2 hU') eab.symm hac_e hcd_e
        · exact no_cd_bridge hb ha hd hc hab.symm hbd hbc had hac hcd.symm (quad_perm2_34 hU') eab.symm had_e (fun h => hcd_e h.symm)
        · exact no_cd_bridge ha hb hc hd hab hac had hbc hbd hcd hU' eab hbc_e hcd_e
        · exact no_cd_bridge ha hb hd hc hab had hac hbd hbc hcd.symm (quad_perm34 hU') eab hbd_e (fun h => hcd_e h.symm)
      · push Not at h4
        have ha_dx : (G.neighborFinset a ∩ U).card = 1 := by
          rw [hU', card_nbr_quad_ld8 G hab hac had hbc hbd hcd]; simp only [eab, h4.1, h4.2.1, ↓reduceIte]
        have hb_dx : (G.neighborFinset b ∩ U).card = 1 := by
          rw [quad_perm2 hU', card_nbr_quad_ld8 G hab.symm hbc hbd hac had hcd]
          simp only [eab.symm, h4.2.2.1, h4.2.2.2, ↓reduceIte]
        have hc_dx : (G.neighborFinset c ∩ U).card = 0 := by
          rw [quad_perm3 hU', card_nbr_quad_ld8 G hac.symm hbc.symm hcd hab had hbd]
          have hca : ¬G.Adj c a := fun h => h4.1 h.symm
          have hcb : ¬G.Adj c b := fun h => h4.2.2.1 h.symm
          simp only [hca, hcb, hcd_e, ↓reduceIte]
        have hd_dx : (G.neighborFinset d ∩ U).card = 0 := by
          rw [quad_perm4 hU', card_nbr_quad_ld8 G had.symm hbd.symm hcd.symm hab hac hbc]
          have hda : ¬G.Adj d a := fun h => h4.2.1 h.symm
          have hdb : ¬G.Adj d b := fun h => h4.2.2.2 h.symm
          have hdc : ¬G.Adj d c := fun h => hcd_e h.symm
          simp only [hda, hdb, hdc, ↓reduceIte]
        have hge1 : 1 ≤ (G.induce (U : Set V)).edgeFinset.card := by
          rw [heGU]; simp only [eab, ↓reduceIte]; split_ifs <;> omega
        have h2_d8 : ∀ x ∈ U, 2 ≤ ex x →
            2 ≤ ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ∧ ∀ w, G.degree w ≤ 8 := by
          intro x hxU hx2
          have := Finset.single_le_sum (f := ex) (fun y _ => Nat.zero_le (ex y)) hxU
          exact ⟨by omega, fun w => (hdeg w).trans (by omega)⟩
        have hG_d8_12 : 2 ≤ ex c ∨ 2 ≤ ex d →
            (G.neighborFinset a ∩ I₀).card + 1 + (G.neighborFinset a ∩ C₀).card ≤ 8 ∧
            (G.neighborFinset b ∩ I₀).card + 1 + (G.neighborFinset b ∩ C₀).card ≤ 8 := by
          intro hcd2
          have hc_le : ex c ≤ ∑ x ∈ U, ex x := Finset.single_le_sum (fun y _ => Nat.zero_le (ex y)) hc
          have hd_le : ex d ≤ ∑ x ∈ U, ex x := Finset.single_le_sum (fun y _ => Nat.zero_le (ex y)) hd
          have hΔ8 : Δ = 8 := by rcases hcd2 with hc2 | hd2 <;> omega
          have ga := hG_acct' a ha; have gb := hG_acct' b hb; omega
        have h1a := hH_acct' a ha; have h1b := hH_acct' b hb
        have h1c := hH_acct' c hc; have h1d := hH_acct' d hd
        exact u4_k2_2k1_contra hC6 hS hdisj hU_I hC_I ha hb hc hd hab hac had hbc hbd hcd
          hU' eab h4.1 h4.2.1 h4.2.2.1 h4.2.2.2 hcd_e hC_le3 (hC_p3_all ha hb hc hd) hcx_le
          (by omega) h2_d8 hG_d8_12 hrx_le (by omega) (by omega) (by omega) (by omega)
  by_cases h_any : G.Adj v₁ v₂ ∨ G.Adj v₁ v₃ ∨ G.Adj v₁ v₄ ∨ G.Adj v₂ v₃ ∨ G.Adj v₂ v₄ ∨ G.Adj v₃ v₄
  · rcases h_any with e | e | e | e | e | e
    · exact with_edge hv1 hv2 hv3 hv4 h21.symm h31.symm h41.symm h32.symm h42.symm h43.symm hU_eq e
    · have hU' : U = {v₁, v₃, v₂, v₄} := by
        rw [hU_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
      exact with_edge hv1 hv3 hv2 hv4 h31.symm h21.symm h41.symm h32 h43.symm h42.symm hU' e
    · have hU' : U = {v₁, v₄, v₂, v₃} := by
        rw [hU_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
      exact with_edge hv1 hv4 hv2 hv3 h41.symm h21.symm h31.symm h42 h43 h32.symm hU' e
    · have hU' : U = {v₂, v₃, v₁, v₄} := by
        rw [hU_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
      exact with_edge hv2 hv3 hv1 hv4 h32.symm h21 h42.symm h31 h43.symm h41.symm hU' e
    · have hU' : U = {v₂, v₄, v₁, v₃} := by
        rw [hU_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
      exact with_edge hv2 hv4 hv1 hv3 h42.symm h21 h32.symm h41 h43 h31.symm hU' e
    · have hU' : U = {v₃, v₄, v₁, v₂} := by
        rw [hU_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩
      exact with_edge hv3 hv4 hv1 hv2 h43.symm h31 h32 h41 h42 h21.symm hU' e
  · push Not at h_any
    have hn_all : ∀ a ∈ U, ∀ b ∈ U, ¬G.Adj a b := fun a ha b hb hadj => by
      simp only [hU_eq, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
      all_goals first
        | exact SimpleGraph.irrefl _ hadj
        | exact h_any.1 hadj | exact h_any.2.1 hadj | exact h_any.2.2.1 hadj | exact h_any.2.2.2.1 hadj
        | exact h_any.2.2.2.2.1 hadj | exact h_any.2.2.2.2.2 hadj
        | exact h_any.1 hadj.symm | exact h_any.2.1 hadj.symm
        | exact h_any.2.2.1 hadj.symm | exact h_any.2.2.2.1 hadj.symm
        | exact h_any.2.2.2.2.1 hadj.symm | exact h_any.2.2.2.2.2 hadj.symm
    have hdx0 : ∀ x ∈ U, (G.neighborFinset x ∩ U).card = 0 := fun x hx =>
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy =>
        let hy' := Finset.mem_inter.mp hy
        hn_all x hx y hy'.2 ((mem_neighborFinset G x y).mp hy'.1))
    have hex_s := sum_quad_eq_ld8 ex hU_eq h21.symm h31.symm h41.symm h32.symm h42.symm h43.symm
    have hC_p3_4k1 : (G.neighborFinset v₁ ∩ C₀).card = 3 ∨ (G.neighborFinset v₂ ∩ C₀).card = 3 ∨
        (G.neighborFinset v₃ ∩ C₀).card = 3 ∨ (G.neighborFinset v₄ ∩ C₀).card = 3 →
        ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ C₀ = {p, q, r} ∧
          (edgeInducedGraph G S hS.1).Adj p q ∧ (edgeInducedGraph G S hS.1).Adj q r := fun h => by
      rcases h with h | h | h | h
      · exact hC_p3_all hv1 hv2 hv3 hv4 (Or.inl h)
      · exact hC_p3_all hv1 hv2 hv3 hv4 (Or.inr (Or.inl h))
      · exact hC_p3_all hv1 hv2 hv3 hv4 (Or.inr (Or.inr (Or.inl h)))
      · exact hC_p3_all hv1 hv2 hv3 hv4 (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have hH_lb4k1 : ∀ x ∈ U, 8 - (G.neighborFinset x ∩ C₀).card - ex x ≤
        ((edgeInducedGraph G S hS.1).neighborFinset x ∩ I₀).card := fun x hx => by
      have := hH_acct' x hx; have := hdx0 x hx; omega
    exact u4_4k1_contra hC6 hS hdisj hU_I hC_I hv1 hv2 hv3 hv4
      h21.symm h31.symm h41.symm h32.symm h42.symm h43.symm hU_eq hn_all
      hC_p3_4k1 hcx_le (by omega) hrx_le hH_lb4k1

theorem u4_algebraic_d8 {V : Type*} [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : 8 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hC6 : IsC6Free G)
    {S : Finset (Sym2 V)} (hS : IsStrongCliqueSet G S)
    {U C₀ : Finset V} (hU_card : U.card = 4) (hdisj : Disjoint U C₀) (hC_le3 : C₀.card ≤ 3)
    (hdel : (delGraph (edgeInducedGraph G S hS.1) U).edgeFinset.card =
      ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card)
    (heC_le2 : ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card ≤ 2) :
    S.card ≤ 5 * Δ - 10 := by
  by_cases he0 : ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card = 0
  · have hC0_edges : ((edgeInducedGraph G S hS.1).induce ((∅ : Finset V) : Set V)).edgeFinset.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
        induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x.1 x.2)
    exact u4_algebraic_d8_core hΔ hdeg hC6 hS hU_card (Finset.disjoint_empty_right U) (by simp)
      (by rw [hC0_edges]; exact hdel.trans he0) (by rw [hC0_edges]; omega) (fun h => by simp at h)
  · by_cases he1 : ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card = 1
    · obtain ⟨e, he⟩ := Finset.card_pos.mp
        (by omega : 0 < ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset.card)
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
      let C₀' : Finset V := {a.1, b.1}
      have hsub : C₀' ⊆ C₀ := Finset.insert_subset_iff.mpr ⟨a.2, Finset.singleton_subset_iff.mpr b.2⟩
      have hdisj' : Disjoint U C₀' :=
        Finset.disjoint_left.mpr fun x hx hc => Finset.disjoint_left.mp hdisj hx (hsub hc)
      have hne_ab : a.1 ≠ b.1 := (edgeInducedGraph G S hS.1).ne_of_adj he
      have hcard2 : C₀'.card = 2 := Finset.card_pair hne_ab
      let f : Sym2 C₀' → Sym2 C₀ := Sym2.map fun x => ⟨x.1, hsub x.2⟩
      have h_le1 : ((edgeInducedGraph G S hS.1).induce (C₀' : Set V)).edgeFinset.card ≤ 1 := by
        refine (Finset.card_le_card_of_injOn f (t := ((edgeInducedGraph G S hS.1).induce (C₀ : Set V)).edgeFinset) ?_ ?_).trans (by omega)
        · intro x hx
          induction x using Sym2.ind with | _ u v =>
          simp only [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.induce_adj, f, Sym2.map_mk] at hx ⊢
          exact hx
        · intro x _ y _ h
          exact Sym2.map.injective (f := fun x : C₀' => (⟨x.1, hsub x.2⟩ : C₀))
            (fun _ _ hxy => Subtype.ext (congrArg (fun z : C₀ => z.1) hxy)) h
      have h_ge1 : 1 ≤ ((edgeInducedGraph G S hS.1).induce (C₀' : Set V)).edgeFinset.card :=
        Finset.card_pos.mpr ⟨s(⟨a.1, by simp [C₀']⟩, ⟨b.1, by simp [C₀']⟩), by
          simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] using he⟩
      exact u4_algebraic_d8_core hΔ hdeg hC6 hS hU_card hdisj' (by omega)
        (by rw [hdel, he1]; omega) (by omega) (fun h => by omega)
    · exact u4_algebraic_d8_core hΔ hdeg hC6 hS hU_card hdisj hC_le3 hdel heC_le2 (fun _ => by omega)

end LD8
