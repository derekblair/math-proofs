module

public import D6.E2Bounds_r9_B

/-!
# D6.E2Bounds_r9_043

Post-`(e1)` `(e2-r9)` cap for `(0, 4, 3)` (`|O| ≤ 5`).
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

private lemma e2_r9_043_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hk11 : (S11_set w).card = 0) (hk10 : (S10_set w).card = 4)
    (hk01 : (S01_set w).card = 3) :
    (O_set w).card ≤ 5 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  let O_match := (O_set w).filter fun o => (w.G'.neighborFinset o ∩ O_set w).card = 1
  let O_iso := (O_set w).filter fun o => (w.G'.neighborFinset o ∩ O_set w).card = 0
  have hO_split : O_match ∪ O_iso = O_set w := by
    ext o; simp only [O_match, O_iso, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro ho
      have hle := c6free_deg_O_le_one w hC6 (by omega) ho
      rcases (by omega : (w.G'.neighborFinset o ∩ O_set w).card = 1 ∨
          (w.G'.neighborFinset o ∩ O_set w).card = 0) with h1 | h0
      · exact Or.inl ⟨ho, h1⟩
      · exact Or.inr ⟨ho, h0⟩
  have hO_disj : Disjoint O_match O_iso := by
    rw [Finset.disjoint_left]; intro o h1 h2
    have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
  have hO_card : O_match.card + O_iso.card = (O_set w).card := by
    rw [← Finset.card_union_of_disjoint hO_disj, hO_split]
  have hmatch_le2 : O_match.card ≤ 2 := c6free_r9_O_match_le_two w hC6 hr9 (by omega)
  have hsplit_S : ∀ o : Fin w.n', (w.G'.neighborFinset o ∩ S_set w).card =
      (w.G'.neighborFinset o ∩ S10_set w).card + (w.G'.neighborFinset o ∩ S01_set w).card := fun o => by
    have hsp := nbr_S_split_card_r9 w o
    have h11 : (w.G'.neighborFinset o ∩ S11_set w).card = 0 := by
      have := Finset.card_le_card (Finset.inter_subset_right : w.G'.neighborFinset o ∩ S11_set w ⊆ S11_set w); omega
    omega
  have hiso_degS : ∀ {o : Fin w.n'}, o ∈ O_iso → 3 ≤ (w.G'.neighborFinset o ∩ S_set w).card := fun {o} ho => by
    have hmin := reduced_min_degree w o
    have hspO := deg_O_split w (Finset.mem_filter.mp ho).1
    have := (Finset.mem_filter.mp ho).2; omega
  let O_A := O_iso.filter fun o => (w.G'.neighborFinset o ∩ S01_set w).card = 0
  let O_B := O_iso.filter fun o => (w.G'.neighborFinset o ∩ S01_set w).card = 1
  let O_C := O_iso.filter fun o => 2 ≤ (w.G'.neighborFinset o ∩ S01_set w).card
  have hiso_le : O_iso.card ≤ O_A.card + O_B.card + O_C.card := by
    have hsub : O_iso ⊆ (O_A ∪ O_B) ∪ O_C := fun o ho => by
      by_cases h0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ho, h0⟩))
      · by_cases h1 : (w.G'.neighborFinset o ∩ S01_set w).card = 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ho, h1⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ho, by omega⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (O_A ∪ O_B) O_C
    have h3 := Finset.card_union_le O_A O_B
    omega
  have no2_in_S10_v0 : ∀ {o₁ o₂ c : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
      c ∈ S10_set w → w.G'.Adj o₁ c → w.G'.Adj o₂ c →
      3 ≤ (w.G'.neighborFinset o₁ ∩ S10_set w).card →
      2 ≤ (w.G'.neighborFinset o₂ ∩ S10_set w).card → False := by
    intro o₁ o₂ c ho₁ ho₂ hne hc10 ho1c ho2c hd1 hd2
    have sub10 : ∀ {o : Fin w.n'}, (w.G'.neighborFinset o ∩ S10_set w).erase c ⊆
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c := by
      intro o x hx
      have hxm := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hxm.1, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hxm.2).2.1⟩,
         (Finset.mem_filter.mp hxm.2).1⟩⟩
    have hc1 : c ∈ w.G'.neighborFinset o₁ ∩ S10_set w :=
      Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₁ c).mpr ho1c, hc10⟩
    have hc2 : c ∈ w.G'.neighborFinset o₂ ∩ S10_set w :=
      Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ c).mpr ho2c, hc10⟩
    have her1 := Finset.card_erase_add_one hc1
    have her2 := Finset.card_erase_add_one hc2
    exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt ho₁ ho₂ hne (Finset.mem_filter.mp hc10).1
      ho1c ho2c
      (by have := Finset.card_le_card (sub10 (o := o₁)); omega)
      (by have := Finset.card_le_card (sub10 (o := o₂)); omega)
  have hOA_le1 : O_A.card ≤ 1 := by
    by_contra hgt1
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < O_A.card)
    have ho1_iso := (Finset.mem_filter.mp ho₁).1; have ho2_iso := (Finset.mem_filter.mp ho₂).1
    have ho1O := (Finset.mem_filter.mp ho1_iso).1; have ho2O := (Finset.mem_filter.mp ho2_iso).1
    have hsp1 := hsplit_S o₁; have hsp2 := hsplit_S o₂
    have d1 := hiso_degS ho1_iso; have d2 := hiso_degS ho2_iso
    have z1 := (Finset.mem_filter.mp ho₁).2; have z2 := (Finset.mem_filter.mp ho₂).2
    have hinter : ((w.G'.neighborFinset o₁ ∩ S10_set w) ∩ (w.G'.neighborFinset o₂ ∩ S10_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (w.G'.neighborFinset o₁ ∩ S10_set w) ∪ (w.G'.neighborFinset o₂ ∩ S10_set w) ⊆ S10_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S10_set w)
        (w.G'.neighborFinset o₂ ∩ S10_set w)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter
    have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
    exact no2_in_S10_v0 ho1O ho2O ho12 (Finset.mem_inter.mp hc1).2
      ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
      ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1) (by omega) (by omega)
  have hOB_uniq : ∀ b ∈ S01_set w, (w.G'.neighborFinset b ∩ O_B).card ≤ 1 := by
    intro b hb
    by_contra hgt1
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (w.G'.neighborFinset b ∩ O_B).card)
    have ho1_B := (Finset.mem_inter.mp ho₁).2; have ho2_B := (Finset.mem_inter.mp ho₂).2
    have ho1_iso := (Finset.mem_filter.mp ho1_B).1; have ho2_iso := (Finset.mem_filter.mp ho2_B).1
    have ho1O := (Finset.mem_filter.mp ho1_iso).1; have ho2O := (Finset.mem_filter.mp ho2_iso).1
    have d1 := hiso_degS ho1_iso; have d2 := hiso_degS ho2_iso
    have hsp1 := hsplit_S o₁; have hsp2 := hsplit_S o₂
    have e1 := (Finset.mem_filter.mp ho1_B).2; have e2 := (Finset.mem_filter.mp ho2_B).2
    have sub10 : ∀ {o : Fin w.n'}, w.G'.neighborFinset o ∩ S10_set w ⊆
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase b := fun {o} x hx => by
      have hx10 := (Finset.mem_inter.mp hx).2
      exact Finset.mem_erase.mpr
        ⟨fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hx10 (h ▸ hb),
         Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
           ⟨(Finset.mem_inter.mp hx).1, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
          (Finset.mem_filter.mp hx10).1⟩⟩
    exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt ho1O ho2O ho12 (Finset.mem_filter.mp hb).1
      ((w.G'.mem_neighborFinset b o₁).mp (Finset.mem_inter.mp ho₁).1).symm
      ((w.G'.mem_neighborFinset b o₂).mp (Finset.mem_inter.mp ho₂).1).symm
      (by have := Finset.card_le_card (sub10 (o := o₁)); omega)
      (by have := Finset.card_le_card (sub10 (o := o₂)); omega)
  have hOB_le3 : O_B.card ≤ 3 := by
    have hdc := double_count_nbrs_le w O_B (S01_set w)
    have hleft : O_B.card ≤ ∑ o ∈ O_B, (w.G'.neighborFinset o ∩ S01_set w).card := by
      calc O_B.card = ∑ _o ∈ O_B, 1 := by simp
        _ ≤ ∑ o ∈ O_B, (w.G'.neighborFinset o ∩ S01_set w).card := Finset.sum_le_sum fun o ho => by
            have := (Finset.mem_filter.mp ho).2; omega
    have hright : ∑ b ∈ S01_set w, (w.G'.neighborFinset b ∩ O_B).card ≤ 3 := by
      calc ∑ b ∈ S01_set w, (w.G'.neighborFinset b ∩ O_B).card
          ≤ ∑ _b ∈ S01_set w, 1 := Finset.sum_le_sum hOB_uniq
        _ = (S01_set w).card := by simp
        _ = 3 := hk01
    omega
  have hOB_hits_sub : ∀ (K : Finset (Fin w.n')), K ⊆ S01_set w →
      (∀ o ∈ O_B, ∀ b ∈ K, ¬ w.G'.Adj o b) → O_B.card ≤ (S01_set w \ K).card := by
    intro K hK_sub hmiss
    have hdc := double_count_nbrs_le w O_B (S01_set w \ K)
    have hleft : O_B.card ≤ ∑ o ∈ O_B, (w.G'.neighborFinset o ∩ (S01_set w \ K)).card := by
      calc O_B.card = ∑ _o ∈ O_B, 1 := by simp
        _ ≤ ∑ o ∈ O_B, (w.G'.neighborFinset o ∩ (S01_set w \ K)).card := by
            refine Finset.sum_le_sum fun o ho => ?_
            have h1 := (Finset.mem_filter.mp ho).2
            obtain ⟨b, hb_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o ∩ S01_set w).card)
            have hb01 := (Finset.mem_inter.mp hb_in).2
            have hob := (w.G'.mem_neighborFinset o b).mp (Finset.mem_inter.mp hb_in).1
            have hb_notK : b ∉ K := fun hbK => hmiss o ho b hbK hob
            exact Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr
              ⟨(w.G'.mem_neighborFinset o b).mpr hob, Finset.mem_sdiff.mpr ⟨hb01, hb_notK⟩⟩⟩
    have hright : ∑ b ∈ S01_set w \ K, (w.G'.neighborFinset b ∩ O_B).card ≤ (S01_set w \ K).card := by
      calc ∑ b ∈ S01_set w \ K, (w.G'.neighborFinset b ∩ O_B).card
          ≤ ∑ _b ∈ S01_set w \ K, 1 := Finset.sum_le_sum fun b hb => hOB_uniq b (Finset.mem_sdiff.mp hb).1
        _ = (S01_set w \ K).card := by simp
    omega
  have hOC_pair_spec : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_C → o₂ ∈ O_C → o₁ ≠ o₂ →
      ∃ (b₁ b₂ a : Fin w.n'), b₁ ∈ S01_set w ∧ b₂ ∈ S01_set w ∧ b₁ ≠ b₂ ∧ a ∈ S10_set w ∧
        w.G'.neighborFinset o₁ ∩ S01_set w = {b₁, b₂} ∧
        w.G'.neighborFinset o₂ ∩ S01_set w = {b₁, b₂} ∧
        w.G'.neighborFinset o₁ ∩ S10_set w = {a} ∧
        w.G'.neighborFinset o₂ ∩ S10_set w = {a} := by
    intro o₁ o₂ ho₁ ho₂ hne
    have ho1_iso := (Finset.mem_filter.mp ho₁).1; have ho2_iso := (Finset.mem_filter.mp ho₂).1
    have ho1O := (Finset.mem_filter.mp ho1_iso).1; have ho2O := (Finset.mem_filter.mp ho2_iso).1
    have hge1 := (Finset.mem_filter.mp ho₁).2; have hge2 := (Finset.mem_filter.mp ho₂).2
    have hinter : ((w.G'.neighborFinset o₁ ∩ S01_set w) ∩ (w.G'.neighborFinset o₂ ∩ S01_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (w.G'.neighborFinset o₁ ∩ S01_set w) ∪ (w.G'.neighborFinset o₂ ∩ S01_set w) ⊆ S01_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S01_set w)
        (w.G'.neighborFinset o₂ ∩ S01_set w)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨b₁, hb₁_int⟩ := hinter
    have hb1_1 := (Finset.mem_inter.mp hb₁_int).1; have hb1_2 := (Finset.mem_inter.mp hb₁_int).2
    have hb1_01 := (Finset.mem_inter.mp hb1_1).2
    have ho1b1 := (w.G'.mem_neighborFinset o₁ b₁).mp (Finset.mem_inter.mp hb1_1).1
    have ho2b1 := (w.G'.mem_neighborFinset o₂ b₁).mp (Finset.mem_inter.mp hb1_2).1
    have sub01 : ∀ {o : Fin w.n'},
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase b₁ =
        (w.G'.neighborFinset o ∩ S01_set w).erase b₁ := fun {o} => by
      ext x; simp only [Finset.mem_erase, Finset.mem_inter, ne_eq]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨⟨hxN, hx1⟩, hxS⟩
        rcases S_set_mem_partition w hxS with h11 | h10 | h01
        · exfalso; have := Finset.card_pos.mpr ⟨x, h11⟩; omega
        · exfalso; exact (Finset.mem_filter.mp h10).2.2 ((w.G'.mem_neighborFinset v1 x).mp hx1)
        · exact ⟨hxN, h01⟩
      · rintro ⟨hxN, hx01⟩
        exact ⟨⟨hxN, (w.G'.mem_neighborFinset v1 x).mpr (Finset.mem_filter.mp hx01).2.2⟩,
          (Finset.mem_filter.mp hx01).1⟩
    have sub10 : ∀ {o : Fin w.n'},
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase b₁ =
        w.G'.neighborFinset o ∩ S10_set w := fun {o} => by
      ext x; simp only [Finset.mem_erase, Finset.mem_inter, ne_eq]
      constructor
      · rintro ⟨_, ⟨hxN, hx0⟩, hxS⟩
        rcases S_set_mem_partition w hxS with h11 | h10 | h01
        · exfalso; have := Finset.card_pos.mpr ⟨x, h11⟩; omega
        · exact ⟨hxN, h10⟩
        · exfalso; exact (Finset.mem_filter.mp h01).2.1 ((w.G'.mem_neighborFinset v0 x).mp hx0)
      · rintro ⟨hxN, hx10⟩
        exact ⟨fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hx10 (h ▸ hb1_01),
          ⟨hxN, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
          (Finset.mem_filter.mp hx10).1⟩
    have hd1 := c6free_common_S_nbr_anchor_dichotomy w hC6 hv1_lt ho1O ho2O hne
      (Finset.mem_filter.mp hb1_01).1 ho1b1 ho2b1
    rw [sub01, sub01] at hd1
    have her1 := Finset.card_erase_add_one hb1_1
    have her2 := Finset.card_erase_add_one hb1_2
    rcases hd1 with hE1 | hE2 | ⟨b₂, hb2_1, hb2_2⟩
    · rw [hE1, Finset.card_empty] at her1; omega
    · rw [hE2, Finset.card_empty] at her2; omega
    · have hb2_ne : b₂ ≠ b₁ := by
        have hm : b₂ ∈ (w.G'.neighborFinset o₁ ∩ S01_set w).erase b₁ := by rw [hb2_1]; simp
        exact (Finset.mem_erase.mp hm).1
      have hb2_in1 : b₂ ∈ w.G'.neighborFinset o₁ ∩ S01_set w := by
        have hm : b₂ ∈ (w.G'.neighborFinset o₁ ∩ S01_set w).erase b₁ := by rw [hb2_1]; simp
        exact (Finset.mem_erase.mp hm).2
      have hb2_in2 : b₂ ∈ w.G'.neighborFinset o₂ ∩ S01_set w := by
        have hm : b₂ ∈ (w.G'.neighborFinset o₂ ∩ S01_set w).erase b₁ := by rw [hb2_2]; simp
        exact (Finset.mem_erase.mp hm).2
      have h01_eq1 : w.G'.neighborFinset o₁ ∩ S01_set w = {b₁, b₂} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxb : x = b₁
          · exact Or.inl hxb
          · have hxm : x ∈ ({b₂} : Finset (Fin w.n')) := by
              rw [← hb2_1]; exact Finset.mem_erase.mpr ⟨hxb, hx⟩
            exact Or.inr (Finset.mem_singleton.mp hxm)
        · rintro (rfl | rfl) <;> assumption
      have h01_eq2 : w.G'.neighborFinset o₂ ∩ S01_set w = {b₁, b₂} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          by_cases hxb : x = b₁
          · exact Or.inl hxb
          · have hxm : x ∈ ({b₂} : Finset (Fin w.n')) := by
              rw [← hb2_2]; exact Finset.mem_erase.mpr ⟨hxb, hx⟩
            exact Or.inr (Finset.mem_singleton.mp hxm)
        · rintro (rfl | rfl) <;> assumption
      have hcard_01_1 : (w.G'.neighborFinset o₁ ∩ S01_set w).card = 2 := by
        rw [h01_eq1, Finset.card_pair hb2_ne.symm]
      have hcard_01_2 : (w.G'.neighborFinset o₂ ∩ S01_set w).card = 2 := by
        rw [h01_eq2, Finset.card_pair hb2_ne.symm]
      have hd1_iso := hiso_degS ho1_iso; have hd2_iso := hiso_degS ho2_iso
      have hsp1 := hsplit_S o₁; have hsp2 := hsplit_S o₂
      have hd0 := c6free_common_S_nbr_anchor_dichotomy w hC6 hv0_lt ho1O ho2O hne
        (Finset.mem_filter.mp hb1_01).1 ho1b1 ho2b1
      rw [sub10, sub10] at hd0
      rcases hd0 with hE10 | hE20 | ⟨a, ha1, ha2⟩
      · rw [hE10, Finset.card_empty] at hsp1; omega
      · rw [hE20, Finset.card_empty] at hsp2; omega
      · have ha10 : a ∈ S10_set w := by
          have hm : a ∈ w.G'.neighborFinset o₁ ∩ S10_set w := by rw [ha1]; simp
          exact (Finset.mem_inter.mp hm).2
        exact ⟨b₁, b₂, a, hb1_01, (Finset.mem_inter.mp hb2_in1).2, hb2_ne.symm, ha10,
          h01_eq1, h01_eq2, ha1, ha2⟩
  have hOC_le2 : O_C.card ≤ 2 := by
    by_contra hgt2
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < O_C.card)
    have hrem : 0 < ((O_C.erase o₁).erase o₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, ho₂⟩),
          Finset.card_erase_of_mem ho₁]; omega
    obtain ⟨o₃, ho3_er⟩ := Finset.card_pos.mp hrem
    have ho32 := (Finset.mem_erase.mp ho3_er).1
    have ho31 := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).1
    have ho₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).2
    have ho1O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₁).1).1
    have ho2O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₂).1).1
    have ho3O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₃).1).1
    obtain ⟨b₁, b₂, a, hb1, hb2, hb12, ha10, h01_1, h01_2, h10_1, h10_2⟩ := hOC_pair_spec ho₁ ho₂ ho12
    obtain ⟨b₁', b₂', a', _, _, _, _, h01_1', h01_3, h10_1', h10_3⟩ := hOC_pair_spec ho₁ ho₃ ho31.symm
    have ha_eq : a' = a := by
      have hm : a' ∈ ({a} : Finset (Fin w.n')) := by rw [← h10_1, h10_1']; simp
      exact Finset.mem_singleton.mp hm
    have hb1'_mem : b₁' ∈ ({b₁, b₂} : Finset (Fin w.n')) := by rw [← h01_1, h01_1']; simp
    have hb2'_mem : b₂' ∈ ({b₁, b₂} : Finset (Fin w.n')) := by rw [← h01_1, h01_1']; simp
    have hb1_in3 : b₁ ∈ w.G'.neighborFinset o₃ ∩ S01_set w := by
      have hset : ({b₁, b₂} : Finset (Fin w.n')) = {b₁', b₂'} := by rw [← h01_1, h01_1']
      rw [h01_3, ← hset]; simp
    have hb2_in3 : b₂ ∈ w.G'.neighborFinset o₃ ∩ S01_set w := by
      have hset : ({b₁, b₂} : Finset (Fin w.n')) = {b₁', b₂'} := by rw [← h01_1, h01_1']
      rw [h01_3, ← hset]; simp
    have ha_in1 : a ∈ w.G'.neighborFinset o₁ ∩ S10_set w := by rw [h10_1]; simp
    have ha_in2 : a ∈ w.G'.neighborFinset o₂ ∩ S10_set w := by rw [h10_2]; simp
    have hb1_in1 : b₁ ∈ w.G'.neighborFinset o₁ ∩ S01_set w := by rw [h01_1]; simp
    have hb2_in2 : b₂ ∈ w.G'.neighborFinset o₂ ∩ S01_set w := by rw [h01_2]; simp
    exact c6free_no_O3_S3_cycle w hC6 ho1O ho2O ho3O ho12 ho31.symm ho32.symm
      (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hb1).1 (Finset.mem_filter.mp hb2).1
      (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb1))
      (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb2))
      hb12
      ((w.G'.mem_neighborFinset o₁ a).mp (Finset.mem_inter.mp ha_in1).1)
      ((w.G'.mem_neighborFinset o₂ a).mp (Finset.mem_inter.mp ha_in2).1).symm
      ((w.G'.mem_neighborFinset o₂ b₂).mp (Finset.mem_inter.mp hb2_in2).1)
      ((w.G'.mem_neighborFinset o₃ b₂).mp (Finset.mem_inter.mp hb2_in3).1).symm
      ((w.G'.mem_neighborFinset o₃ b₁).mp (Finset.mem_inter.mp hb1_in3).1)
      ((w.G'.mem_neighborFinset o₁ b₁).mp (Finset.mem_inter.mp hb1_in1).1).symm
  -- Also if O_C.card = 2 then O_B.card ≤ 1:
  have hOC2_OB1 : O_C.card = 2 → O_B.card ≤ 1 := by
    intro hC2
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < O_C.card)
    obtain ⟨b₁, b₂, a, hb1, hb2, hb12, _, h01_1, _, h10_1, _⟩ := hOC_pair_spec ho₁ ho₂ ho12
    have hK_sub : ({b₁, b₂} : Finset (Fin w.n')) ⊆ S01_set w := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb1
      · rw [Finset.mem_singleton.mp hx]; exact hb2
    have hmiss : ∀ o' ∈ O_B, ∀ b ∈ ({b₁, b₂} : Finset (Fin w.n')), ¬ w.G'.Adj o' b := by
      intro o' ho' b hbK ho'b
      have ho'_iso := (Finset.mem_filter.mp ho').1
      have ho'O := (Finset.mem_filter.mp ho'_iso).1
      have ho1O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₁).1).1
      have hd' := hiso_degS ho'_iso; have hsp' := hsplit_S o'; have e' := (Finset.mem_filter.mp ho').2
      have hb01 := hK_sub hbK
      have hne_o : o' ≠ o₁ := fun h => by
        have c1 := (Finset.mem_filter.mp ho₁).2; rw [h] at e'; omega
      have hb_in1 : b ∈ w.G'.neighborFinset o₁ ∩ S01_set w := by rw [h01_1]; exact hbK
      have ho1b := (w.G'.mem_neighborFinset o₁ b).mp (Finset.mem_inter.mp hb_in1).1
      have sub10_er : ∀ {o : Fin w.n'}, w.G'.neighborFinset o ∩ S10_set w ⊆
          ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase b := fun {o} x hx => by
        have hx10 := (Finset.mem_inter.mp hx).2
        exact Finset.mem_erase.mpr
          ⟨fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hx10 (h ▸ hb01),
           Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
             ⟨(Finset.mem_inter.mp hx).1, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
            (Finset.mem_filter.mp hx10).1⟩⟩
      have ha1_card : (w.G'.neighborFinset o₁ ∩ S10_set w).card = 1 := by rw [h10_1, Finset.card_singleton]
      exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt ho'O ho1O hne_o (Finset.mem_filter.mp hb01).1
        ho'b ho1b
        (by have := Finset.card_le_card (sub10_er (o := o')); omega)
        (by have := Finset.card_le_card (sub10_er (o := o₁)); omega)
    have hle := hOB_hits_sub {b₁, b₂} hK_sub hmiss
    have hsdiff := Finset.card_sdiff_add_card_inter (S01_set w) {b₁, b₂}
    have hinter_eq : S01_set w ∩ {b₁, b₂} = {b₁, b₂} := Finset.inter_eq_right.mpr hK_sub
    have hcp := Finset.card_pair hb12
    rw [hinter_eq] at hsdiff; omega
  by_cases hm_empty : O_match.card = 0
  · omega
  · obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm_empty)
    have hm1O := (Finset.mem_filter.mp hm₁).1
    have hdeg1 := (Finset.mem_filter.mp hm₁).2
    obtain ⟨m₂, hm₂_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset m₁ ∩ O_set w).card)
    have hm2O := (Finset.mem_inter.mp hm₂_in).2
    have hm12 := (w.G'.mem_neighborFinset m₁ m₂).mp (Finset.mem_inter.mp hm₂_in).1
    obtain ⟨hmS1, hmS2, hdisjm, hsidem⟩ := c6free_r9_O_edge_props w hC6 hr9 hm1O hm2O hm12
    have hm_in_10 : w.G'.neighborFinset m₁ ∩ S_set w ⊆ S10_set w ∧
        w.G'.neighborFinset m₂ ∩ S_set w ⊆ S10_set w := by
      rcases hsidem with h10 | h01
      · exact ⟨fun x hx => h10 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
            (Finset.mem_inter.mp hx).2⟩),
          fun x hx => h10 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
            (Finset.mem_inter.mp hx).2⟩)⟩
      · exfalso
        have hsub : (w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w) ⊆ S01_set w := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx | hx
          · exact h01 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
              (Finset.mem_inter.mp hx).2⟩)
          · exact h01 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
              (Finset.mem_inter.mp hx).2⟩)
        have hle := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdisjm] at hle; omega
    have hm12_union_eq : (w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w) = S10_set w := by
      have hsub := Finset.union_subset hm_in_10.1 hm_in_10.2
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_union_of_disjoint hdisjm]; omega)
    have hOA_0 : O_A.card = 0 := by
      by_contra hA_pos
      obtain ⟨o₃, ho₃⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA_pos)
      have ho3_iso := (Finset.mem_filter.mp ho₃).1; have ho3O := (Finset.mem_filter.mp ho3_iso).1
      have d3 := hiso_degS ho3_iso; have z3 := (Finset.mem_filter.mp ho₃).2; have hsp3 := hsplit_S o₃
      have ho3_not_m1 : o₃ ≠ m₁ := fun h => by have := (Finset.mem_filter.mp ho3_iso).2; rw [h] at this; omega
      have ho3_not_m2 : o₃ ≠ m₂ := fun h => by
        have h1 := (Finset.mem_filter.mp ho3_iso).2
        have hm2_degO : (w.G'.neighborFinset m₂ ∩ O_set w).card = 1 := by
          have := Finset.card_pos.mpr ⟨m₁, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset m₂ m₁).mpr hm12.symm, hm1O⟩⟩
          have := c6free_deg_O_le_one w hC6 (by omega) hm2O; omega
        rw [h] at h1; omega
      have hsub10_eq : ∀ {m : Fin w.n'}, w.G'.neighborFinset m ∩ S_set w ⊆ S10_set w →
          w.G'.neighborFinset m ∩ S10_set w = w.G'.neighborFinset m ∩ S_set w := fun hsub =>
        Finset.ext fun x => ⟨fun hx => Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1⟩,
          fun hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hsub hx⟩⟩
      have hm1_10 : 2 ≤ (w.G'.neighborFinset m₁ ∩ S10_set w).card := by rw [hsub10_eq hm_in_10.1]; exact hmS1
      have hm2_10 : 2 ≤ (w.G'.neighborFinset m₂ ∩ S10_set w).card := by rw [hsub10_eq hm_in_10.2]; exact hmS2
      have hinter : (((w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w)) ∩
          (w.G'.neighborFinset o₃ ∩ S10_set w)).Nonempty := by
        rw [hm12_union_eq]
        have hsub_r : w.G'.neighborFinset o₃ ∩ S10_set w ⊆ S10_set w := Finset.inter_subset_right
        rw [Finset.inter_eq_right.mpr hsub_r]
        exact Finset.card_pos.mp (by omega)
      obtain ⟨c, hc⟩ := hinter
      have hc12 := Finset.mem_union.mp (Finset.mem_inter.mp hc).1
      have hc3 := (Finset.mem_inter.mp hc).2
      have hc10 := (Finset.mem_inter.mp hc3).2
      have ho3c := (w.G'.mem_neighborFinset o₃ c).mp (Finset.mem_inter.mp hc3).1
      rcases hc12 with hc1 | hc2
      · exact no2_in_S10_v0 ho3O hm1O ho3_not_m1 hc10 ho3c
          ((w.G'.mem_neighborFinset m₁ c).mp (Finset.mem_inter.mp hc1).1) (by omega) hm1_10
      · exact no2_in_S10_v0 ho3O hm2O ho3_not_m2 hc10 ho3c
          ((w.G'.mem_neighborFinset m₂ c).mp (Finset.mem_inter.mp hc2).1) (by omega) hm2_10
    by_cases hC2 : O_C.card = 2
    · have hOB1 := hOC2_OB1 hC2; omega
    · by_contra hgt5
      have hOB_eq3 : O_B.card = 3 := by omega
      have hOC_eq1 : O_C.card = 1 := by omega
      -- Every o ∈ O_B must have N(o) ∩ S10 ⊆ N(m₁) or ⊆ N(m₂), else it meets both m₁ and m₂!
      have hOB_side : ∀ o ∈ O_B, w.G'.neighborFinset o ∩ S10_set w ⊆ w.G'.neighborFinset m₁ ∩ S_set w ∨
          w.G'.neighborFinset o ∩ S10_set w ⊆ w.G'.neighborFinset m₂ ∩ S_set w := by
        intro o ho
        have ho_iso := (Finset.mem_filter.mp ho).1; have hoO := (Finset.mem_filter.mp ho_iso).1
        have d := hiso_degS ho_iso; have hsp := hsplit_S o; have e := (Finset.mem_filter.mp ho).2
        have ho_not_m1 : o ≠ m₁ := fun h => by have := (Finset.mem_filter.mp ho_iso).2; rw [h] at this; omega
        have ho_not_m2 : o ≠ m₂ := fun h => by
          have h1 := (Finset.mem_filter.mp ho_iso).2
          have hm2_degO : (w.G'.neighborFinset m₂ ∩ O_set w).card = 1 := by
            have := Finset.card_pos.mpr ⟨m₁, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset m₂ m₁).mpr hm12.symm, hm1O⟩⟩
            have := c6free_deg_O_le_one w hC6 (by omega) hm2O; omega
          rw [h] at h1; omega
        have hmeet : (w.G'.neighborFinset o ∩ S10_set w) ⊆
            (w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w) := by
          rw [hm12_union_eq]; exact Finset.inter_subset_right
        by_cases hm1_sub : w.G'.neighborFinset o ∩ S10_set w ⊆ w.G'.neighborFinset m₁ ∩ S_set w
        · exact Or.inl hm1_sub
        · by_cases hm2_sub : w.G'.neighborFinset o ∩ S10_set w ⊆ w.G'.neighborFinset m₂ ∩ S_set w
          · exact Or.inr hm2_sub
          · exfalso
            -- Since N(o) ∩ S10 is not contained in N(m₁) and not contained in N(m₂),
            -- it has a vertex x₁ ∈ N(m₁) and a vertex x₂ ∈ N(m₂), x₁ ≠ x₂!
            rw [Finset.not_subset] at hm1_sub hm2_sub
            obtain ⟨x₂, hx2_in, hx2_not1⟩ := hm1_sub
            obtain ⟨x₁, hx1_in, hx1_not2⟩ := hm2_sub
            have hx2_12 := Finset.mem_union.mp (hmeet hx2_in)
            have hx1_12 := Finset.mem_union.mp (hmeet hx1_in)
            have hx2_m2 : x₂ ∈ w.G'.neighborFinset m₂ ∩ S_set w :=
              hx2_12.elim (fun h => absurd h hx2_not1) id
            have hx1_m1 : x₁ ∈ w.G'.neighborFinset m₁ ∩ S_set w :=
              hx1_12.elim id (fun h => absurd h hx1_not2)
            -- Consider x₁ ∈ N(o) ∩ N(m₁) ∩ S10: then N(m₁)∩S = {x₁, y} has card 2, N(o)∩S10 has x₁, x₂!
            have hm1_card2 : (w.G'.neighborFinset m₁ ∩ S_set w).card = 2 := by
              have hle := Finset.card_le_card (Finset.union_subset hm_in_10.1 hm_in_10.2)
              rw [Finset.card_union_of_disjoint hdisjm] at hle; omega
            have hm1_v0 : w.G'.neighborFinset m₁ ∩ S_set w ⊆ w.G'.neighborFinset v0 := fun x hx =>
              (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp (hm_in_10.1 hx)).2.1
            have ho_v0 : w.G'.neighborFinset o ∩ S10_set w ⊆ w.G'.neighborFinset v0 := fun x hx =>
              (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2.1
            have hsub_o : ((w.G'.neighborFinset o ∩ S10_set w).erase x₁) ⊆
                ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase x₁ := fun x hx => by
              have hxm := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
              exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_inter.mpr
                ⟨Finset.mem_inter.mpr ⟨hxm.1, ho_v0 (Finset.mem_erase.mp hx).2⟩, (Finset.mem_filter.mp hxm.2).1⟩⟩
            have hsub_m1 : ((w.G'.neighborFinset m₁ ∩ S_set w).erase x₁) ⊆
                ((w.G'.neighborFinset m₁ ∩ w.G'.neighborFinset v0) ∩ S_set w).erase x₁ := fun x hx => by
              have hx' := Finset.mem_erase.mp hx
              exact Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_inter.mpr
                ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx'.2).1, hm1_v0 hx'.2⟩,
                 (Finset.mem_inter.mp hx'.2).2⟩⟩
            have hd_dich := c6free_common_S_nbr_anchor_dichotomy w hC6 hv0_lt hoO hm1O ho_not_m1
              (Finset.mem_filter.mp (Finset.mem_inter.mp hx1_in).2).1
              ((w.G'.mem_neighborFinset o x₁).mp (Finset.mem_inter.mp hx1_in).1)
              ((w.G'.mem_neighborFinset m₁ x₁).mp (Finset.mem_inter.mp hx1_m1).1)
            have her_o := Finset.card_erase_add_one hx1_in
            have her_m1 := Finset.card_erase_add_one hx1_m1
            have hle_o := Finset.card_le_card hsub_o
            have hle_m1 := Finset.card_le_card hsub_m1
            rcases hd_dich with hEo | hEm | ⟨u, huo, hum⟩
            · rw [hEo, Finset.card_empty] at hle_o; omega
            · rw [hEm, Finset.card_empty] at hle_m1; omega
            · have hx12_ne : x₂ ≠ x₁ := fun h => hx2_not1 (h ▸ hx1_m1)
              have hx2_in_er : x₂ ∈ ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase x₁ :=
                hsub_o (Finset.mem_erase.mpr ⟨hx12_ne, hx2_in⟩)
              have hx2_eq_u : x₂ = u := by rw [huo] at hx2_in_er; exact Finset.mem_singleton.mp hx2_in_er
              have hm_pos_er : 0 < ((w.G'.neighborFinset m₁ ∩ S_set w).erase x₁).card := by omega
              obtain ⟨y, hy_er⟩ := Finset.card_pos.mp hm_pos_er
              have hy_in_er : y ∈ ((w.G'.neighborFinset m₁ ∩ w.G'.neighborFinset v0) ∩ S_set w).erase x₁ := hsub_m1 hy_er
              have hy_eq_u : y = u := by rw [hum] at hy_in_er; exact Finset.mem_singleton.mp hy_in_er
              have hx2_in_m1 : x₂ ∈ w.G'.neighborFinset m₁ ∩ S_set w := by
                rw [hx2_eq_u, ← hy_eq_u]; exact (Finset.mem_erase.mp hy_er).2
              exact hx2_not1 hx2_in_m1
      -- O_B has size 3, so at least 2 elements o₁ ≠ o₂ ∈ O_B lie on the same side (hence share a ∈ S10)!
      let OB_1 := O_B.filter fun o => w.G'.neighborFinset o ∩ S10_set w ⊆ w.G'.neighborFinset m₁ ∩ S_set w
      let OB_2 := O_B.filter fun o => w.G'.neighborFinset o ∩ S10_set w ⊆ w.G'.neighborFinset m₂ ∩ S_set w
      have hOB_12 : O_B.card ≤ OB_1.card + OB_2.card := by
        have hsub : O_B ⊆ OB_1 ∪ OB_2 := fun o ho => by
          rcases hOB_side o ho with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ho, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ho, h⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h_same_pair : ∃ o₁ ∈ O_B, ∃ o₂ ∈ O_B, o₁ ≠ o₂ ∧
          ((w.G'.neighborFinset o₁ ∩ S10_set w) ∩ (w.G'.neighborFinset o₂ ∩ S10_set w)).Nonempty := by
        have hit_pair : ∀ {m : Fin w.n'} (K : Finset (Fin w.n')),
            (w.G'.neighborFinset m ∩ S_set w).card = 2 →
            K ⊆ O_B → 2 ≤ K.card →
            (∀ o ∈ K, w.G'.neighborFinset o ∩ S10_set w ⊆ w.G'.neighborFinset m ∩ S_set w) →
            ∃ o₁ ∈ O_B, ∃ o₂ ∈ O_B, o₁ ≠ o₂ ∧
              ((w.G'.neighborFinset o₁ ∩ S10_set w) ∩ (w.G'.neighborFinset o₂ ∩ S10_set w)).Nonempty := by
          intro m K hm2 hKB hK2 hm_sub
          obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
          have ho1B := hKB ho₁; have ho2B := hKB ho₂
          have d1 := hiso_degS (Finset.mem_filter.mp ho1B).1; have d2 := hiso_degS (Finset.mem_filter.mp ho2B).1
          have hsp1 := hsplit_S o₁; have hsp2 := hsplit_S o₂
          have e1 := (Finset.mem_filter.mp ho1B).2; have e2 := (Finset.mem_filter.mp ho2B).2
          refine ⟨o₁, ho1B, o₂, ho2B, ho12, ?_⟩
          have hle := Finset.card_le_card (Finset.union_subset (hm_sub o₁ ho₁) (hm_sub o₂ ho₂))
          have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S10_set w)
            (w.G'.neighborFinset o₂ ∩ S10_set w)
          exact Finset.card_pos.mp (by omega)
        have hm1_c2 : (w.G'.neighborFinset m₁ ∩ S_set w).card = 2 := by
          have hle := Finset.card_le_card (Finset.union_subset hm_in_10.1 hm_in_10.2)
          rw [Finset.card_union_of_disjoint hdisjm] at hle; omega
        have hm2_c2 : (w.G'.neighborFinset m₂ ∩ S_set w).card = 2 := by
          have hle := Finset.card_le_card (Finset.union_subset hm_in_10.1 hm_in_10.2)
          rw [Finset.card_union_of_disjoint hdisjm] at hle; omega
        by_cases h1_ge2 : 2 ≤ OB_1.card
        · exact hit_pair OB_1 hm1_c2 (Finset.filter_subset _ _) h1_ge2 fun _ ho => (Finset.mem_filter.mp ho).2
        · exact hit_pair OB_2 hm2_c2 (Finset.filter_subset _ _) (by omega) fun _ ho => (Finset.mem_filter.mp ho).2
      obtain ⟨o₁, ho1_B, o₂, ho2_B, ho12, ⟨a, ha_int⟩⟩ := h_same_pair
      have ha1 := (Finset.mem_inter.mp ha_int).1; have ha2 := (Finset.mem_inter.mp ha_int).2
      have ha10 := (Finset.mem_inter.mp ha1).2
      obtain ⟨o_s, ho_s⟩ := Finset.card_pos.mp (by omega : 0 < O_C.card)
      have ho_s_iso := (Finset.mem_filter.mp ho_s).1; have ho_sO := (Finset.mem_filter.mp ho_s_iso).1
      have ho_s_01_ge2 := (Finset.mem_filter.mp ho_s).2
      have hos_10_empty : (w.G'.neighborFinset o_s ∩ S10_set w).card = 0 := by
        by_contra h10_pos
        let K := w.G'.neighborFinset o_s ∩ S01_set w
        have hK_sub : K ⊆ S01_set w := Finset.inter_subset_right
        have hmiss' : ∀ o ∈ O_B, ∀ b ∈ K, ¬ w.G'.Adj o b := by
          intro o hoB b hbK hob
          have ho_iso := (Finset.mem_filter.mp hoB).1; have hoO := (Finset.mem_filter.mp ho_iso).1
          have d := hiso_degS ho_iso; have hsp := hsplit_S o; have e := (Finset.mem_filter.mp hoB).2
          have hne_os : o ≠ o_s := fun h => by rw [h] at e; omega
          have hb01 := hK_sub hbK
          have sub10_er : ∀ {u : Fin w.n'}, w.G'.neighborFinset u ∩ S10_set w ⊆
              ((w.G'.neighborFinset u ∩ w.G'.neighborFinset v0) ∩ S_set w).erase b := fun {u} x hx => by
            have hx10 := (Finset.mem_inter.mp hx).2
            exact Finset.mem_erase.mpr
              ⟨fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hx10 (h ▸ hb01),
               Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
                 ⟨(Finset.mem_inter.mp hx).1, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
                (Finset.mem_filter.mp hx10).1⟩⟩
          exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt hoO ho_sO hne_os (Finset.mem_filter.mp hb01).1
            hob ((w.G'.mem_neighborFinset o_s b).mp (Finset.mem_inter.mp hbK).1)
            (by have := Finset.card_le_card (sub10_er (u := o)); omega)
            (by have := Finset.card_le_card (sub10_er (u := o_s)); omega)
        have hle := hOB_hits_sub K hK_sub hmiss'
        have hsdiff := Finset.card_sdiff_add_card_inter (S01_set w) K
        have hinter_eq : S01_set w ∩ K = K := Finset.inter_eq_right.mpr hK_sub
        rw [hinter_eq] at hsdiff
        dsimp only [K] at hle hsdiff; omega
      have hsp_s := hsplit_S o_s; have ds_c := hiso_degS ho_s_iso
      have h01_s_le : (w.G'.neighborFinset o_s ∩ S01_set w).card ≤ 3 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
      have heq_os : w.G'.neighborFinset o_s ∩ S01_set w = S01_set w :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have ho1_iso := (Finset.mem_filter.mp ho1_B).1; have ho1O := (Finset.mem_filter.mp ho1_iso).1
      have ho2_iso := (Finset.mem_filter.mp ho2_B).1; have ho2O := (Finset.mem_filter.mp ho2_iso).1
      have e1 := (Finset.mem_filter.mp ho1_B).2; have e2 := (Finset.mem_filter.mp ho2_B).2
      obtain ⟨b₁, hb1_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₁ ∩ S01_set w).card)
      obtain ⟨b₂, hb2_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₂ ∩ S01_set w).card)
      have hb1_01 := (Finset.mem_inter.mp hb1_in).2; have hb2_01 := (Finset.mem_inter.mp hb2_in).2
      have ho1b1 := (w.G'.mem_neighborFinset o₁ b₁).mp (Finset.mem_inter.mp hb1_in).1
      have ho2b2 := (w.G'.mem_neighborFinset o₂ b₂).mp (Finset.mem_inter.mp hb2_in).1
      have hb12 : b₁ ≠ b₂ := by
        intro h; subst h
        have hm1 : o₁ ∈ w.G'.neighborFinset b₁ ∩ O_B :=
          Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset b₁ o₁).mpr ho1b1.symm, ho1_B⟩
        have hm2 : o₂ ∈ w.G'.neighborFinset b₁ ∩ O_B :=
          Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset b₁ o₂).mpr ho2b2.symm, ho2_B⟩
        have hlt := Finset.one_lt_card.mpr ⟨o₁, hm1, o₂, hm2, ho12⟩
        have := hOB_uniq b₁ hb1_01; omega
      have hb1_in_s : w.G'.Adj o_s b₁ := (w.G'.mem_neighborFinset o_s b₁).mp (by
        have hm : b₁ ∈ w.G'.neighborFinset o_s ∩ S01_set w := by rw [heq_os]; exact hb1_01
        exact (Finset.mem_inter.mp hm).1)
      have hb2_in_s : w.G'.Adj o_s b₂ := (w.G'.mem_neighborFinset o_s b₂).mp (by
        have hm : b₂ ∈ w.G'.neighborFinset o_s ∩ S01_set w := by rw [heq_os]; exact hb2_01
        exact (Finset.mem_inter.mp hm).1)
      have hne_1s : o₁ ≠ o_s := fun h => by rw [h] at e1; omega
      have hne_2s : o₂ ≠ o_s := fun h => by rw [h] at e2; omega
      exact c6free_no_O3_S3_cycle w hC6 ho1O ho2O ho_sO ho12 hne_1s hne_2s
        (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hb1_01).1 (Finset.mem_filter.mp hb2_01).1
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb1_01))
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb2_01))
        hb12
        ((w.G'.mem_neighborFinset o₁ a).mp (Finset.mem_inter.mp ha1).1)
        ((w.G'.mem_neighborFinset o₂ a).mp (Finset.mem_inter.mp ha2).1).symm
        ho2b2 hb2_in_s.symm hb1_in_s ho1b1.symm

theorem e2_r9_043 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (h11 : w.k11 = 0) (h10 : w.k10 = 4) (h01 : w.k01 = 3) :
    (O_set w.toReducedWitness).card ≤ 5 :=
  e2_r9_043_rw w.toReducedWitness hC6 hr9
    (by rw [S11_card_pw w, h11]) (by rw [S10_card_pw w, h10]) (by rw [S01_card_pw w, h01])

end

end D6
