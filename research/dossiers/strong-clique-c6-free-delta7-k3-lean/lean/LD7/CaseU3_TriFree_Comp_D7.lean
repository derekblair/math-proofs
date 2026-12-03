/-
  `LD7/CaseU3_TriFree_Comp_D7.lean`: Barrier 4 (`|U| = 3`, `Δ = 7`) triangle-free component
  and `C₅` extraction helpers, split from `CaseU3_TriFree_D7` so every module stays `≤ 420` LOC.
-/

import LD7.CaseU3_K4P_D7

namespace LD7

open scoped Classical
open SimpleGraph CCKP43 LD3 LD8

private lemma trifree_three_miss_edge {V : Type*} [Fintype V] (H : SimpleGraph V)
    {C : Finset V} {x y z : V} (_hxC : x ∈ C) (_hyC : y ∈ C) (hzC : z ∈ C)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hC_eq : C = {x, y, z}) (hmiss : ¬ H.Adj x y) :
    (H.induce (C : Set V)).edgeFinset.card ≤ 2 := by
  have hsum := sum_degIn_eq_twice_card_induce H C
  have hdx : (H.neighborFinset x ∩ C).card ≤ 1 := by
    refine (Finset.card_le_card (fun w hw => ?_)).trans (Finset.card_singleton z).le
    have hw' := Finset.mem_inter.mp hw
    have hadj : H.Adj x w := (H.mem_neighborFinset x w).mp hw'.1
    rw [hC_eq] at hw'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw'.2 with hwx | hwy | hwz
    · rw [hwx] at hadj; exact absurd hadj (H.loopless.irrefl x)
    · rw [hwy] at hadj; exact absurd hadj hmiss
    · rw [hwz]; exact Finset.mem_singleton_self z
  have hdy : (H.neighborFinset y ∩ C).card ≤ 1 := by
    refine (Finset.card_le_card (fun w hw => ?_)).trans (Finset.card_singleton z).le
    have hw' := Finset.mem_inter.mp hw
    have hadj : H.Adj y w := (H.mem_neighborFinset y w).mp hw'.1
    rw [hC_eq] at hw'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw'.2 with hwx | hwy | hwz
    · rw [hwx] at hadj; exact absurd hadj.symm hmiss
    · rw [hwy] at hadj; exact absurd hadj (H.loopless.irrefl y)
    · rw [hwz]; exact Finset.mem_singleton_self z
  have hdz : (H.neighborFinset z ∩ C).card ≤ 2 := by
    have hsub : H.neighborFinset z ∩ C ⊆ C.erase z := fun w hw =>
      Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset z w).mp (Finset.mem_inter.mp hw).1)).symm,
        (Finset.mem_inter.mp hw).2⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem hzC, hC_eq,
      Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have hs_eq : ∑ w ∈ C, (H.neighborFinset w ∩ C).card =
      (H.neighborFinset x ∩ C).card + (H.neighborFinset y ∩ C).card + (H.neighborFinset z ∩ C).card := by
    conv_lhs => arg 1; rw [hC_eq]
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; omega
  omega

theorem trifree_edges_le_two_d7 {V : Type*} [Fintype V] (H : SimpleGraph V)
    {C : Finset V} (hC : C.card ≤ 3)
    (htri : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, H.Adj x y → H.Adj y z → ¬ H.Adj x z) :
    (H.induce (C : Set V)).edgeFinset.card ≤ 2 := by
  have hk2 : (H.induce (C : Set V)).edgeFinset.card ≤ C.card.choose 2 := by
    have hcoe : Fintype.card (C : Set V) = C.card := Fintype.card_coe C
    simpa [hcoe] using (card_edgeFinset_le_card_choose_two (G := H.induce (C : Set V)))
  rcases (by omega : C.card ≤ 2 ∨ C.card = 3) with hle2 | h3
  · rcases (by omega : C.card = 0 ∨ C.card = 1 ∨ C.card = 2) with h0 | h1 | h2
    · rw [h0] at hk2; exact hk2.trans (by decide)
    · rw [h1] at hk2; exact hk2.trans (by decide)
    · rw [h2] at hk2; exact hk2.trans (by decide)
  · obtain ⟨a, b, c, hab, hac, hbc, hC_eq⟩ := Finset.card_eq_three.mp h3
    have ha : a ∈ C := by rw [hC_eq]; simp
    have hb : b ∈ C := by rw [hC_eq]; simp
    have hc : c ∈ C := by rw [hC_eq]; simp
    have hnot_all : ¬ H.Adj a b ∨ ¬ H.Adj b c ∨ ¬ H.Adj a c := by
      by_contra hall; push Not at hall
      exact htri a ha b hb c hc hall.1 hall.2.1 hall.2.2
    rcases hnot_all with h | h | h
    · exact trifree_three_miss_edge H ha hb hc hab hac hbc hC_eq h
    · exact trifree_three_miss_edge H hb hc ha hbc hab.symm hac.symm
        (by rw [hC_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h
    · exact trifree_three_miss_edge H ha hc hb hac hab hbc.symm
        (by rw [hC_eq]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h

theorem trifree_edges_le_four_d7 {V : Type*} [Fintype V] (H : SimpleGraph V)
    {C : Finset V} (hC : C.card = 4)
    (htri : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, H.Adj x y → H.Adj y z → ¬ H.Adj x z) :
    (H.induce (C : Set V)).edgeFinset.card ≤ 4 := by
  have hsum := sum_degIn_eq_twice_card_induce H C
  by_cases hex3 : ∃ a ∈ C, 3 ≤ (H.neighborFinset a ∩ C).card
  · obtain ⟨a, haC, ha3⟩ := hex3
    have hsub : H.neighborFinset a ∩ C ⊆ C.erase a := fun w hw => by
      have hw' := Finset.mem_inter.mp hw
      exact Finset.mem_erase.mpr ⟨(H.ne_of_adj ((H.mem_neighborFinset a w).mp hw'.1)).symm, hw'.2⟩
    have heq : H.neighborFinset a ∩ C = C.erase a :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem haC, hC]; exact ha3)
    have hno_rest : ∀ w ∈ C.erase a, (H.neighborFinset w ∩ C).card ≤ 1 := fun w hw => by
      have hwC : w ∈ C := (Finset.mem_erase.mp hw).2
      have hsub_w : H.neighborFinset w ∩ C ⊆ {a} := fun z hz => by
        have hz' := Finset.mem_inter.mp hz
        by_contra hza
        have hz_er : z ∈ C.erase a := Finset.mem_erase.mpr ⟨fun h => hza (Finset.mem_singleton.mpr h), hz'.2⟩
        have haz : H.Adj a z := (H.mem_neighborFinset a z).mp (Finset.mem_inter.mp (heq ▸ hz_er)).1
        have haw : H.Adj a w := (H.mem_neighborFinset a w).mp (Finset.mem_inter.mp (heq ▸ hw)).1
        exact htri a haC w hwC z hz'.2 haw ((H.mem_neighborFinset w z).mp hz'.1) haz
      exact (Finset.card_le_card hsub_w).trans (by simp)
    have hsum_split : ∑ w ∈ C, (H.neighborFinset w ∩ C).card =
        (H.neighborFinset a ∩ C).card + ∑ w ∈ C.erase a, (H.neighborFinset w ∩ C).card :=
      (Finset.add_sum_erase C (fun w => (H.neighborFinset w ∩ C).card) haC).symm
    have hsum_rest : ∑ w ∈ C.erase a, (H.neighborFinset w ∩ C).card ≤ 3 := by
      calc ∑ w ∈ C.erase a, (H.neighborFinset w ∩ C).card ≤ ∑ _w ∈ C.erase a, 1 :=
            Finset.sum_le_sum fun w hw => hno_rest w hw
        _ = (C.erase a).card * 1 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 3 := by rw [Finset.card_erase_of_mem haC, hC]
    have hle3 : (H.neighborFinset a ∩ C).card ≤ 3 := (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem haC, hC])
    omega
  · push Not at hex3
    have hsum_le : ∑ w ∈ C, (H.neighborFinset w ∩ C).card ≤ 8 := by
      calc ∑ w ∈ C, (H.neighborFinset w ∩ C).card ≤ ∑ _w ∈ C, 2 :=
            Finset.sum_le_sum fun w hw => Nat.le_of_lt_succ (hex3 w hw)
        _ = C.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
        _ = 8 := by rw [hC]
    omega

theorem exists_trifree_comp_five_d7 {V : Type*} [Fintype V]
    {H : SimpleGraph V} {U : Finset V}
    (hTB : U.card + compHalfSum H U ≤ 5) (hU : U.card = 3)
    (htri : ∀ x y z : V, x ∉ U → y ∉ U → z ∉ U → H.Adj x y → H.Adj y z → ¬ H.Adj x z)
    (hdel5 : 5 ≤ (delGraph H U).edgeFinset.card) :
    ∃ C₀ : Finset V, Disjoint U C₀ ∧ C₀.card = 5 ∧
      5 ≤ (H.induce (C₀ : Set V)).edgeFinset.card ∧
      (delGraph H U).edgeFinset.card = (H.induce (C₀ : Set V)).edgeFinset.card ∧
      ∀ e ∈ H.edgeFinset, (∃ u ∈ U, u ∈ e) ∨ (∀ v ∈ e, v ∈ C₀) := by
  set D := delGraph H U
  have hcomp_le2 : compHalfSum H U ≤ 2 := by omega
  have comp_edges_eq : ∀ c : D.ConnectedComponent, ∀ C_c : Finset V,
      C_c = c.supp.toFinset.image Subtype.val →
      (D.induce c.supp).edgeFinset.card = (H.induce (C_c : Set V)).edgeFinset.card := fun c C_c hCc => by
    have hdisj_c : Disjoint U C_c := Finset.disjoint_left.mpr fun u huU huC => by
      rw [hCc] at huC; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp huC
      exact (by simpa using w.2 : w.1 ∉ U) huU
    have hC_mem : ∀ v (hv : v ∉ U), v ∈ C_c ↔ ⟨v, by simpa using hv⟩ ∈ c.supp := fun v hv => by
      rw [hCc]; simp only [Finset.mem_image, Set.mem_toFinset]
      exact ⟨fun ⟨⟨w, hw⟩, hw_s, heq⟩ => (Subtype.ext heq : (⟨w, hw⟩ : _) = ⟨v, by simpa using hv⟩) ▸ hw_s,
        fun h => ⟨⟨v, by simpa using hv⟩, h, rfl⟩⟩
    let f : c.supp → C_c := fun v => ⟨v.1.1, by rw [hCc]; exact Finset.mem_image.mpr ⟨v.1, Set.mem_toFinset.mpr v.2, rfl⟩⟩
    refine Finset.card_bij (fun e _ => e.map f) ?_ ?_ ?_
    · intro e he; induction e using Sym2.ind with | _ x y =>
      have hadj : H.Adj x.1.1 y.1.1 := (by simpa [D, LD3.delGraph, mem_edgeFinset, mem_edgeSet] using he :
        x.1.1 ∉ U ∧ y.1.1 ∉ U ∧ H.Adj x.1.1 y.1.1).2.2
      simpa [f, mem_edgeFinset, mem_edgeSet] using hadj
    · intro _ _ _ _ heq
      exact Sym2.map.injective (f := f) (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : C_c => z.1) h))) heq
    · intro e he; induction e using Sym2.ind with | _ x y =>
      have hadj : H.Adj x.1 y.1 := by simpa [mem_edgeFinset, mem_edgeSet] using he
      have hxU : x.1 ∉ U := Finset.disjoint_right.mp hdisj_c x.2
      have hyU : y.1 ∉ U := Finset.disjoint_right.mp hdisj_c y.2
      refine ⟨s(⟨⟨x.1, by simpa using hxU⟩, (hC_mem x.1 hxU).mp x.2⟩,
                 ⟨⟨y.1, by simpa using hyU⟩, (hC_mem y.1 hyU).mp y.2⟩), ?_, by simp [f]⟩
      simpa [D, LD3.delGraph, mem_edgeFinset, mem_edgeSet] using ⟨hxU, hyU, hadj⟩
  have hcomp_exists : ∃ c : D.ConnectedComponent, 2 ≤ c.supp.ncard / 2 := by
    by_contra hnone; push Not at hnone
    have hcomp_le : ∀ c : D.ConnectedComponent, (D.induce c.supp).edgeFinset.card ≤ 2 * (c.supp.ncard / 2) := fun c => by
      let C_c := c.supp.toFinset.image Subtype.val
      have heq := comp_edges_eq c C_c rfl
      have hCc_card : C_c.card = c.supp.ncard := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
      have hlt : C_c.card ≤ 3 := by have := hnone c; omega
      have hdisj_c : Disjoint U C_c := Finset.disjoint_left.mpr fun u huU huC => by
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp huC
        exact (by simpa using w.2 : w.1 ∉ U) huU
      have htri_c : ∀ x ∈ C_c, ∀ y ∈ C_c, ∀ z ∈ C_c, H.Adj x y → H.Adj y z → ¬ H.Adj x z := fun x hx y hy z hz =>
        htri x y z (Finset.disjoint_right.mp hdisj_c hx)
          (Finset.disjoint_right.mp hdisj_c hy)
          (Finset.disjoint_right.mp hdisj_c hz)
      have h2 := trifree_edges_le_two_d7 H hlt htri_c
      rcases (by omega : c.supp.ncard ≤ 1 ∨ (2 ≤ c.supp.ncard ∧ c.supp.ncard ≤ 3)) with _ | hl
      · have hk2 : (D.induce c.supp).edgeFinset.card ≤ (c.supp.ncard).choose 2 := by
          have hcard : Fintype.card c.supp = c.supp.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
          simpa [hcard] using (card_edgeFinset_le_card_choose_two (G := D.induce c.supp))
        rcases (by omega : c.supp.ncard = 0 ∨ c.supp.ncard = 1) with h0 | h1
        · rw [h0] at hk2 ⊢; exact hk2.trans (by decide)
        · rw [h1] at hk2 ⊢; exact hk2.trans (by decide)
      · have : c.supp.ncard / 2 = 1 := by omega
        omega
    have hD_le : D.edgeFinset.card ≤ 2 * compHalfSum H U := by
      rw [card_edgeFinset_delGraph_eq_sum_components H U]
      calc ∑ c : D.ConnectedComponent, (D.induce c.supp).edgeFinset.card
          ≤ ∑ c : D.ConnectedComponent, 2 * (c.supp.ncard / 2) := Finset.sum_le_sum fun c _ => hcomp_le c
        _ = 2 * compHalfSum H U := (Finset.mul_sum _ _ _).symm
    dsimp only [D] at hD_le; omega
  obtain ⟨c, hc_ge2⟩ := hcomp_exists
  have hc_single : c.supp.ncard / 2 ≤ compHalfSum H U :=
    Finset.single_le_sum (fun x _ => Nat.zero_le (x.supp.ncard / 2)) (Finset.mem_univ c)
  have hc_eq2 : c.supp.ncard / 2 = 2 := by omega
  have hother0 : ∀ c' : D.ConnectedComponent, c' ≠ c → c'.supp.ncard ≤ 1 := fun c' hc' => by
    have hsum := Finset.sum_le_sum_of_subset (f := fun x : D.ConnectedComponent => x.supp.ncard / 2)
      (Finset.subset_univ ({c, c'} : Finset D.ConnectedComponent))
    rw [Finset.sum_pair hc'.symm] at hsum
    change c.supp.ncard / 2 + c'.supp.ncard / 2 ≤ compHalfSum H U at hsum
    omega
  have hD_eq_c : D.edgeFinset.card = (D.induce c.supp).edgeFinset.card := by
    rw [card_edgeFinset_delGraph_eq_sum_components H U]
    have h0 : ∀ c' : D.ConnectedComponent, c' ≠ c → (D.induce c'.supp).edgeFinset.card = 0 := fun c' hc' => by
      have hcard : Fintype.card c'.supp = c'.supp.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hk2 : (D.induce c'.supp).edgeFinset.card ≤ (c'.supp.ncard).choose 2 := by
        simpa [hcard] using (card_edgeFinset_le_card_choose_two (G := D.induce c'.supp))
      have hle1 := hother0 c' hc'
      rcases (by omega : c'.supp.ncard = 0 ∨ c'.supp.ncard = 1) with h0' | h1'
      · rw [h0'] at hk2; exact le_antisymm (hk2.trans (by decide)) (Nat.zero_le _)
      · rw [h1'] at hk2; exact le_antisymm (hk2.trans (by decide)) (Nat.zero_le _)
    rw [← Finset.add_sum_erase Finset.univ (fun x : D.ConnectedComponent => (D.induce x.supp).edgeFinset.card)
      (Finset.mem_univ c)]
    have hrest0 : ∑ x ∈ Finset.univ.erase c, (D.induce x.supp).edgeFinset.card = 0 :=
      Finset.sum_eq_zero fun x hx => h0 x (Finset.mem_erase.mp hx).1
    omega
  set C₀ : Finset V := c.supp.toFinset.image Subtype.val
  have hdisj : Disjoint U C₀ := Finset.disjoint_left.mpr fun u huU huC => by
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp huC
    exact (by simpa using w.2 : w.1 ∉ U) huU
  have hD_c_eq_H := comp_edges_eq c C₀ rfl
  have hC₀_ncard : C₀.card = c.supp.ncard := by
    rw [show C₀ = c.supp.toFinset.image Subtype.val from rfl,
      Finset.card_image_of_injective _ Subtype.val_injective, Set.ncard_eq_toFinset_card']
  have htri_C0 : ∀ x ∈ C₀, ∀ y ∈ C₀, ∀ z ∈ C₀, H.Adj x y → H.Adj y z → ¬ H.Adj x z := fun x hx y hy z hz =>
    htri x y z (Finset.disjoint_right.mp hdisj hx)
      (Finset.disjoint_right.mp hdisj hy)
      (Finset.disjoint_right.mp hdisj hz)
  have hC₀_5 : C₀.card = 5 := by
    rcases (by omega : C₀.card = 4 ∨ C₀.card = 5) with h4 | h5
    · have := trifree_edges_le_four_d7 H h4 htri_C0
      dsimp only [D] at hD_eq_c hD_c_eq_H; omega
    · exact h5
  dsimp only [D] at hD_eq_c hD_c_eq_H
  refine ⟨C₀, hdisj, hC₀_5, by omega, hD_eq_c.trans hD_c_eq_H, ?_⟩
  intro e he; induction e using Sym2.ind with | _ x y =>
  by_cases hxu : x ∈ U
  · exact Or.inl ⟨x, hxu, Sym2.mem_mk_left x y⟩
  · by_cases hyu : y ∈ U
    · exact Or.inl ⟨y, hyu, Sym2.mem_mk_right x y⟩
    · right
      have hadj_H : H.Adj x y := H.mem_edgeSet.mp (H.mem_edgeFinset.mp he)
      let x' : ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := ⟨x, by simpa using hxu⟩
      let y' : ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts := ⟨y, by simpa using hyu⟩
      have hadj_D : D.Adj x' y' := by simpa [D, LD3.delGraph] using ⟨hxu, hyu, hadj_H⟩
      have hcomp_eq : D.connectedComponentMk x' = D.connectedComponentMk y' :=
        ConnectedComponent.connectedComponentMk_eq_of_adj hadj_D
      have hge2_x : 2 ≤ (D.connectedComponentMk x').supp.ncard := by
        have hsub : ({x', y'} : Set ((⊤ : H.Subgraph).deleteVerts (U : Set V)).verts) ⊆
            (D.connectedComponentMk x').supp := fun z hz => by
          rcases hz with hzx | hzy
          · rw [hzx]; exact (D.connectedComponentMk x').mem_supp_iff x' |>.mpr rfl
          · rw [hzy]; exact (D.connectedComponentMk x').mem_supp_iff y' |>.mpr hcomp_eq.symm
        have hne : x' ≠ y' := fun h => hadj_H.ne (congrArg Subtype.val h)
        have := Set.ncard_le_ncard hsub (Set.toFinite _); rwa [Set.ncard_pair hne] at this
      have hcc : D.connectedComponentMk x' = c := by by_contra hne; have := hother0 _ hne; omega
      intro v hv; rw [Sym2.mem_iff] at hv
      have hC_mem : ∀ w (hw : w ∉ U), w ∈ C₀ ↔ ⟨w, by simpa using hw⟩ ∈ c.supp := fun w hw => by
        simp only [C₀, Finset.mem_image, Set.mem_toFinset]
        exact ⟨fun ⟨⟨z, hz⟩, hz_s, heq⟩ => (Subtype.ext heq : (⟨z, hz⟩ : _) = ⟨w, by simpa using hw⟩) ▸ hz_s,
          fun h => ⟨⟨w, by simpa using hw⟩, h, rfl⟩⟩
      rcases hv with hvx | hvy
      · rw [hvx]; exact (hC_mem x hxu).mpr (hcc ▸ ((D.connectedComponentMk x').mem_supp_iff x').mpr rfl)
      · rw [hvy]; exact (hC_mem y hyu).mpr (hcc ▸ hcomp_eq ▸ ((D.connectedComponentMk y').mem_supp_iff y').mpr rfl)

theorem c5_2reg_extract_d7 {V : Type*} [Fintype V] (H : SimpleGraph V)
    {C₀ : Finset V} (hC₀ : C₀.card = 5)
    (htri : ∀ x ∈ C₀, ∀ y ∈ C₀, ∀ z ∈ C₀, H.Adj x y → H.Adj y z → ¬ H.Adj x z)
    (hreg : ∀ v ∈ C₀, (H.neighborFinset v ∩ C₀).card = 2) :
    ∃ v₀ v₁ v₂ v₃ v₄ : V,
      C₀ = {v₀, v₁, v₂, v₃, v₄} ∧
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₀ ≠ v₄ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧ v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧
      H.Adj v₀ v₁ ∧ H.Adj v₁ v₂ ∧ H.Adj v₂ v₃ ∧ H.Adj v₃ v₄ ∧ H.Adj v₄ v₀ := by
  obtain ⟨v₀, hv0⟩ := Finset.card_pos.mp (by omega : 0 < C₀.card)
  obtain ⟨v₁, v₄, hv14, hN0⟩ := Finset.card_eq_two.mp (hreg v₀ hv0)
  have hv1N : v₁ ∈ H.neighborFinset v₀ ∩ C₀ := by rw [hN0]; simp
  have hv4N : v₄ ∈ H.neighborFinset v₀ ∩ C₀ := by rw [hN0]; simp
  have hv1C : v₁ ∈ C₀ := (Finset.mem_inter.mp hv1N).2
  have hv4C : v₄ ∈ C₀ := (Finset.mem_inter.mp hv4N).2
  have e01 : H.Adj v₀ v₁ := (H.mem_neighborFinset v₀ v₁).mp (Finset.mem_inter.mp hv1N).1
  have e04 : H.Adj v₀ v₄ := (H.mem_neighborFinset v₀ v₄).mp (Finset.mem_inter.mp hv4N).1
  have hv01 : v₀ ≠ v₁ := H.ne_of_adj e01
  have hv04 : v₀ ≠ v₄ := H.ne_of_adj e04
  have hn14 : ¬ H.Adj v₁ v₄ := fun h => htri v₀ hv0 v₁ hv1C v₄ hv4C e01 h e04
  have hv0_N1 : v₀ ∈ H.neighborFinset v₁ ∩ C₀ :=
    Finset.mem_inter.mpr ⟨(H.mem_neighborFinset v₁ v₀).mpr e01.symm, hv0⟩
  have her1 : ((H.neighborFinset v₁ ∩ C₀).erase v₀).card = 1 := by
    rw [Finset.card_erase_of_mem hv0_N1, hreg v₁ hv1C]
  obtain ⟨v₂, hv2_eq⟩ := Finset.card_eq_one.mp her1
  have hv2N1 : v₂ ∈ (H.neighborFinset v₁ ∩ C₀).erase v₀ := by rw [hv2_eq]; exact Finset.mem_singleton_self v₂
  have hv20 : v₂ ≠ v₀ := (Finset.mem_erase.mp hv2N1).1
  have hv2C : v₂ ∈ C₀ := (Finset.mem_inter.mp (Finset.mem_erase.mp hv2N1).2).2
  have e12 : H.Adj v₁ v₂ := (H.mem_neighborFinset v₁ v₂).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hv2N1).2).1
  have hv12 : v₁ ≠ v₂ := H.ne_of_adj e12
  have hv24 : v₂ ≠ v₄ := fun h => hn14 (h ▸ e12)
  have hN1 : H.neighborFinset v₁ ∩ C₀ = {v₀, v₂} := by
    rw [← Finset.insert_erase hv0_N1, hv2_eq]
  let K₄ : Finset V := {v₀, v₁, v₂, v₄}
  have hK4_sub : K₄ ⊆ C₀ := fun z hz => by
    simp only [K₄, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h <;> rw [h] <;> assumption
  have hK4_card : K₄.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hv01, hv20.symm, hv04]),
      Finset.card_insert_of_notMem (by simp [hv12, hv14]), Finset.card_pair hv24]
  have hsdiff1 : (C₀ \ K₄).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hK4_sub; omega
  obtain ⟨v₃, hv3_eq⟩ := Finset.card_eq_one.mp hsdiff1
  have hv3m : v₃ ∈ C₀ \ K₄ := by rw [hv3_eq]; exact Finset.mem_singleton_self v₃
  have hv3C : v₃ ∈ C₀ := (Finset.mem_sdiff.mp hv3m).1
  have hv3n : v₃ ∉ K₄ := (Finset.mem_sdiff.mp hv3m).2
  have hv03 : v₀ ≠ v₃ := fun h => hv3n (by simp [K₄, h])
  have hv13 : v₁ ≠ v₃ := fun h => hv3n (by simp [K₄, h])
  have hv23 : v₂ ≠ v₃ := fun h => hv3n (by simp [K₄, h])
  have hv34 : v₃ ≠ v₄ := fun h => hv3n (by simp [K₄, h])
  have hN3_sub : H.neighborFinset v₃ ∩ C₀ ⊆ {v₂, v₄} := fun z hz => by
    have hz' := Finset.mem_inter.mp hz
    have hadj : H.Adj v₃ z := (H.mem_neighborFinset v₃ z).mp hz'.1
    have hC_eq : C₀ = insert v₃ K₄ := by
      refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv3C, hK4_sub⟩) ?_).symm
      rw [Finset.card_insert_of_notMem hv3n, hK4_card, hC₀]
    rw [hC_eq] at hz'
    simp only [K₄, Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz'.2 with hv3_eq | hv0_eq | hv1_eq | hv2_eq | hv4_eq
    · rw [hv3_eq] at hadj; exact absurd hadj (H.loopless.irrefl v₃)
    · rw [hv0_eq] at hadj
      have hv3_in0 : v₃ ∈ H.neighborFinset v₀ ∩ C₀ :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset v₀ v₃).mpr hadj.symm, hv3C⟩
      rw [hN0] at hv3_in0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv3_in0
      rcases hv3_in0 with h | h <;> [exact absurd h hv13.symm; exact absurd h hv34]
    · rw [hv1_eq] at hadj
      have hv3_in1 : v₃ ∈ H.neighborFinset v₁ ∩ C₀ :=
        Finset.mem_inter.mpr ⟨(H.mem_neighborFinset v₁ v₃).mpr hadj.symm, hv3C⟩
      rw [hN1] at hv3_in1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv3_in1
      rcases hv3_in1 with h | h <;> [exact absurd h hv03.symm; exact absurd h hv23.symm]
    · rw [hv2_eq]; simp
    · rw [hv4_eq]; simp
  have hN3_eq : H.neighborFinset v₃ ∩ C₀ = {v₂, v₄} :=
    Finset.eq_of_subset_of_card_le hN3_sub (by rw [Finset.card_pair hv24, hreg v₃ hv3C])
  have e23 : H.Adj v₂ v₃ := ((H.mem_neighborFinset v₃ v₂).mp
    (Finset.mem_inter.mp (by rw [hN3_eq]; simp : v₂ ∈ H.neighborFinset v₃ ∩ C₀)).1).symm
  have e34 : H.Adj v₃ v₄ := (H.mem_neighborFinset v₃ v₄).mp
    (Finset.mem_inter.mp (by rw [hN3_eq]; simp : v₄ ∈ H.neighborFinset v₃ ∩ C₀)).1
  have hC_final : C₀ = {v₀, v₁, v₂, v₃, v₄} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hv01, hv20.symm, hv03, hv04]),
      Finset.card_insert_of_notMem (by simp [hv12, hv13, hv14]),
      Finset.card_insert_of_notMem (by simp [hv23, hv24]), Finset.card_pair hv34, hC₀]
  exact ⟨v₀, v₁, v₂, v₃, v₄, hC_final, hv01, hv20.symm, hv03, hv04, hv12, hv13, hv14, hv23, hv24, hv34,
    e01, e12, e23, e34, e04.symm⟩

end LD7