module

public import D6.E2Bounds_r9_A

/-!
# D6.E2Bounds_r9_B

Post-`(e1)` `(e2-r9)` outside-size caps for `r₀ = 9` on `(1, 4, 2)` and `(0, 5, 2)`:
* `(1, 4, 2) → |O| ≤ 3`
* `(0, 5, 2) → |O| ≤ 4`
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

lemma double_count_nbrs_le {Δ T : ℕ} (w : ReducedWitness Δ T)
    (A B : Finset (Fin w.n')) :
    (∑ a ∈ A, (w.G'.neighborFinset a ∩ B).card) =
    ∑ b ∈ B, (w.G'.neighborFinset b ∩ A).card := by
  have h1 : ∀ a ∈ A, (w.G'.neighborFinset a ∩ B).card =
      ∑ b ∈ B, if w.G'.Adj a b then 1 else 0 := by
    intro a _
    rw [← Finset.card_filter]
    congr 1; ext b; simp [Finset.mem_inter, Finset.mem_filter, w.G'.mem_neighborFinset, and_comm]
  have h2 : ∀ b ∈ B, (w.G'.neighborFinset b ∩ A).card =
      ∑ a ∈ A, if w.G'.Adj a b then 1 else 0 := by
    intro b _
    rw [← Finset.card_filter]
    congr 1; ext a; simp [Finset.mem_inter, Finset.mem_filter, w.G'.mem_neighborFinset, and_comm, adj_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

private lemma e2_r9_142_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hk11 : (S11_set w).card = 1) (hk10 : (S10_set w).card = 4)
    (hk01 : (S01_set w).card = 2) :
    (O_set w).card ≤ 3 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (S11_set w).card)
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
  have hmatch_le2 : O_match.card ≤ 2 :=
    c6free_r9_O_match_le_two w hC6 hr9 (by omega)
  let O_iso0 := O_iso.filter fun o => Disjoint (w.G'.neighborFinset o) (S01_set w)
  let O_iso1 := O_iso.filter fun o => Disjoint (w.G'.neighborFinset o) (S10_set w)
  have hiso_part : ∀ o ∈ O_iso, o ∈ O_iso0 ∨ o ∈ O_iso1 := by
    intro o ho
    have hoO := (Finset.mem_filter.mp ho).1
    have hdeg0 := (Finset.mem_filter.mp ho).2
    have hmin := reduced_min_degree w o; have hspO := deg_O_split w hoO
    have hno_both : ¬ ((w.G'.neighborFinset o ∩ S10_set w).Nonempty ∧
        (w.G'.neighborFinset o ∩ S01_set w).Nonempty) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha10 := (Finset.mem_inter.mp ha).2; have hb01 := (Finset.mem_inter.mp hb).2
      exact c6free_no_bridge_S w hC6 (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hb01).1
        (Finset.mem_filter.mp hx₁).1
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb01))
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hx₁) ha10)
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hx₁) hb01)
        hoO (Finset.mem_filter.mp ha10).2.1
        ((w.G'.mem_neighborFinset o a).mp (Finset.mem_inter.mp ha).1).symm
        ((w.G'.mem_neighborFinset o b).mp (Finset.mem_inter.mp hb).1)
        (Finset.mem_filter.mp hb01).2.2.symm
        (Finset.mem_filter.mp hx₁).2.2 (Finset.mem_filter.mp hx₁).2.1.symm
    by_cases h01_0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0
    · refine Or.inl (Finset.mem_filter.mpr ⟨ho, ?_⟩)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp h01_0] at hm; exact Finset.notMem_empty x hm
    · have h10_0 : (w.G'.neighborFinset o ∩ S10_set w).card = 0 := by
        by_contra h10_pos
        exact hno_both ⟨Finset.card_pos.mp (Nat.pos_of_ne_zero h10_pos),
          Finset.card_pos.mp (Nat.pos_of_ne_zero h01_0)⟩
      refine Or.inr (Finset.mem_filter.mpr ⟨ho, ?_⟩)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset o ∩ S10_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp h10_0] at hm; exact Finset.notMem_empty x hm
  have hiso_le : O_iso.card ≤ O_iso0.card + O_iso1.card := by
    have hsub : O_iso ⊆ O_iso0 ∪ O_iso1 := fun o ho => by
      rcases hiso_part o ho with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hiso_degS : ∀ {o : Fin w.n'}, o ∈ O_iso → 3 ≤ (w.G'.neighborFinset o ∩ S_set w).card := fun {o} ho => by
    have hmin := reduced_min_degree w o
    have hspO := deg_O_split w (Finset.mem_filter.mp ho).1
    have := (Finset.mem_filter.mp ho).2
    omega
  have hiso1_le1 : O_iso1.card ≤ 1 := by
    by_contra hgt1
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < O_iso1.card)
    have ho1_iso := (Finset.mem_filter.mp ho₁).1; have hdj1 := (Finset.mem_filter.mp ho₁).2
    have ho2_iso := (Finset.mem_filter.mp ho₂).1; have hdj2 := (Finset.mem_filter.mp ho₂).2
    have ho1O := (Finset.mem_filter.mp ho1_iso).1; have ho2O := (Finset.mem_filter.mp ho2_iso).1
    have hd1 := hiso_degS ho1_iso; have hd2 := hiso_degS ho2_iso
    have h01_eq : ∀ {o : Fin w.n'}, o ∈ O_iso → Disjoint (w.G'.neighborFinset o) (S10_set w) →
        S01_set w ⊆ w.G'.neighborFinset o := fun {o} ho hdj => by
      have hoO := (Finset.mem_filter.mp ho).1
      have hspS := nbr_S_split_card_r9 w o
      have hd := hiso_degS ho
      have h11_le1 : (w.G'.neighborFinset o ∩ S11_set w).card ≤ 1 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
      have h10_0 : (w.G'.neighborFinset o ∩ S10_set w).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdj)
      have heq : w.G'.neighborFinset o ∩ S01_set w = S01_set w :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      intro x hx; have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := by rw [heq]; exact hx
      exact (Finset.mem_inter.mp hm).1
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (S01_set w).card)
    exact r9_no_two_anchor_sub w hC6 hv1_lt ho1O ho2O ho12 (Finset.mem_filter.mp hb₁).1
      ((w.G'.mem_neighborFinset o₁ b₁).mp (h01_eq ho1_iso hdj1 hb₁))
      ((w.G'.mem_neighborFinset o₂ b₁).mp (h01_eq ho2_iso hdj2 hb₁))
      (disj_S10_sub_v1 w hdj1) (disj_S10_sub_v1 w hdj2) hd1 (by omega)
  have hiso0_le1 : O_iso0.card ≤ 1 := by
    by_contra hgt1
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < O_iso0.card)
    have ho1_iso := (Finset.mem_filter.mp ho₁).1; have hdj1 := (Finset.mem_filter.mp ho₁).2
    have ho2_iso := (Finset.mem_filter.mp ho₂).1; have hdj2 := (Finset.mem_filter.mp ho₂).2
    have ho1O := (Finset.mem_filter.mp ho1_iso).1; have ho2O := (Finset.mem_filter.mp ho2_iso).1
    have hd1 := hiso_degS ho1_iso; have hd2 := hiso_degS ho2_iso
    have sub_v0S : ∀ {o : Fin w.n'}, Disjoint (w.G'.neighborFinset o) (S01_set w) →
        w.G'.neighborFinset o ∩ S_set w ⊆ S11_set w ∪ S10_set w := fun hdj x hx => by
      rcases S_set_mem_partition w (Finset.mem_inter.mp hx).2 with h11 | h10 | h01
      · exact Finset.mem_union_left _ h11
      · exact Finset.mem_union_right _ h10
      · exact absurd h01 (Finset.disjoint_left.mp hdj (Finset.mem_inter.mp hx).1)
    have hinter : ((w.G'.neighborFinset o₁ ∩ S_set w) ∩ (w.G'.neighborFinset o₂ ∩ S_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset (sub_v0S hdj1) (sub_v0S hdj2))
      have hu := Finset.card_union_le (S11_set w) (S10_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S_set w)
        (w.G'.neighborFinset o₂ ∩ S_set w)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter
    have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
    exact r9_no_two_anchor_sub w hC6 hv0_lt ho1O ho2O ho12 (Finset.mem_inter.mp hc1).2
      ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
      ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
      (disj_S01_sub_v0 w hdj1) (disj_S01_sub_v0 w hdj2) hd1 (by omega)
  by_cases hm_empty : O_match.card = 0
  · omega
  · have hm_pos : 0 < O_match.card := Nat.pos_of_ne_zero hm_empty
    obtain ⟨m₁, hm₁⟩ := Finset.card_pos.mp hm_pos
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
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjm] at hle; omega
    have hiso0_empty : O_iso0.card = 0 := by
      by_contra hiso_pos
      obtain ⟨o₃, ho₃⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hiso_pos)
      have ho3_iso := (Finset.mem_filter.mp ho₃).1; have hdj3 := (Finset.mem_filter.mp ho₃).2
      have ho3O := (Finset.mem_filter.mp ho3_iso).1
      have hd3 := hiso_degS ho3_iso
      have ho3_not_m1 : o₃ ≠ m₁ := fun h => by
        have h1 := (Finset.mem_filter.mp ho3_iso).2; rw [h] at h1; omega
      have ho3_not_m2 : o₃ ≠ m₂ := fun h => by
        have h1 := (Finset.mem_filter.mp ho3_iso).2
        have hm2_degO : (w.G'.neighborFinset m₂ ∩ O_set w).card = 1 := by
          have := Finset.card_pos.mpr ⟨m₁, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset m₂ m₁).mpr hm12.symm, hm1O⟩⟩
          have := c6free_deg_O_le_one w hC6 (by omega) hm2O; omega
        rw [h] at h1; omega
      have hsp3 := nbr_S_split_card_r9 w o₃
      have h01_3 : (w.G'.neighborFinset o₃ ∩ S01_set w).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdj3)
      have h11_3 : (w.G'.neighborFinset o₃ ∩ S11_set w).card ≤ 1 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
      have h10_3_ge2 : 2 ≤ (w.G'.neighborFinset o₃ ∩ S10_set w).card := by omega
      have hm12_S_sub : (w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w) ⊆ S10_set w :=
        Finset.union_subset hm_in_10.1 hm_in_10.2
      have hinter : (((w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w)) ∩
          (w.G'.neighborFinset o₃ ∩ S10_set w)).Nonempty := by
        have hle := Finset.card_le_card (Finset.union_subset hm12_S_sub
          (Finset.inter_subset_right : w.G'.neighborFinset o₃ ∩ S10_set w ⊆ S10_set w))
        have hie := Finset.card_union_add_card_inter
          ((w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w))
          (w.G'.neighborFinset o₃ ∩ S10_set w)
        rw [Finset.card_union_of_disjoint hdisjm] at hie
        exact Finset.card_pos.mp (by omega)
      have m_sub_v0 : ∀ {m : Fin w.n'}, w.G'.neighborFinset m ∩ S_set w ⊆ S10_set w →
          w.G'.neighborFinset m ∩ S_set w ⊆ w.G'.neighborFinset v0 := fun hsub x hx =>
        (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp (hsub hx)).2.1
      obtain ⟨c, hc⟩ := hinter
      have hc12 := Finset.mem_union.mp (Finset.mem_inter.mp hc).1
      have hc3 := (Finset.mem_inter.mp hc).2
      have hcS : c ∈ S_set w := (Finset.mem_filter.mp (Finset.mem_inter.mp hc3).2).1
      have ho3c := (w.G'.mem_neighborFinset o₃ c).mp (Finset.mem_inter.mp hc3).1
      rcases hc12 with hc1 | hc2
      · exact r9_no_two_anchor_sub w hC6 hv0_lt ho3O hm1O ho3_not_m1 hcS ho3c
          ((w.G'.mem_neighborFinset m₁ c).mp (Finset.mem_inter.mp hc1).1)
          (disj_S01_sub_v0 w hdj3) (m_sub_v0 hm_in_10.1) hd3 hmS1
      · exact r9_no_two_anchor_sub w hC6 hv0_lt ho3O hm2O ho3_not_m2 hcS ho3c
          ((w.G'.mem_neighborFinset m₂ c).mp (Finset.mem_inter.mp hc2).1)
          (disj_S01_sub_v0 w hdj3) (m_sub_v0 hm_in_10.2) hd3 hmS2
    omega

private lemma e2_r9_052_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hk11 : (S11_set w).card = 0) (hk10 : (S10_set w).card = 5)
    (hk01 : (S01_set w).card = 2) :
    (O_set w).card ≤ 4 := by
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
  let O_3p := O_iso.filter fun o => 3 ≤ (w.G'.neighborFinset o ∩ S10_set w).card
  let O_2 := O_iso.filter fun o => (w.G'.neighborFinset o ∩ S10_set w).card = 2
  let O_1 := O_iso.filter fun o => (w.G'.neighborFinset o ∩ S10_set w).card ≤ 1
  have hiso_union_le : O_iso.card ≤ O_3p.card + (O_2 ∪ O_1).card := by
    have hsub : O_iso ⊆ O_3p ∪ (O_2 ∪ O_1) := fun o ho => by
      by_cases h3 : 3 ≤ (w.G'.neighborFinset o ∩ S10_set w).card
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ho, h3⟩)
      · by_cases h2 : (w.G'.neighborFinset o ∩ S10_set w).card = 2
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ho, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ho, by omega⟩))
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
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
  have hO3p_le1 : O_3p.card ≤ 1 := by
    by_contra hgt1
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < O_3p.card)
    have ho1O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₁).1).1
    have ho2O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₂).1).1
    have hd1 := (Finset.mem_filter.mp ho₁).2; have hd2 := (Finset.mem_filter.mp ho₂).2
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
      ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1) hd1 (by omega)
  have hO2_le2 : O_2.card ≤ 2 := by
    have hsub_O : O_2 ⊆ O_set w := fun o ho => (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1
    have hcard_pos_01 : ∀ o ∈ O_2, 1 ≤ (w.G'.neighborFinset o ∩ S01_set w).card := fun o ho => by
      have h1 := hiso_degS (Finset.mem_filter.mp ho).1
      have h2 := (Finset.mem_filter.mp ho).2
      have h3 := hsplit_S o; omega
    have huniq_b : ∀ b ∈ S01_set w, (w.G'.neighborFinset b ∩ O_2).card ≤ 1 := by
      intro b hb
      by_contra hgt1
      obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (w.G'.neighborFinset b ∩ O_2).card)
      have ho1_2 := (Finset.mem_inter.mp ho₁).2; have ho2_2 := (Finset.mem_inter.mp ho₂).2
      have ho1O := hsub_O ho1_2; have ho2O := hsub_O ho2_2
      have h10_1 := (Finset.mem_filter.mp ho1_2).2; have h10_2 := (Finset.mem_filter.mp ho2_2).2
      have sub10 : ∀ {o : Fin w.n'}, w.G'.neighborFinset o ∩ S10_set w ⊆
          ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase b := fun {o} x hx => by
        have hxN := (Finset.mem_inter.mp hx).1; have hx10 := (Finset.mem_inter.mp hx).2
        have hxb : x ≠ b := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hx10 (h ▸ hb)
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hxN, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
           (Finset.mem_filter.mp hx10).1⟩⟩
      exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt ho1O ho2O ho12 (Finset.mem_filter.mp hb).1
        ((w.G'.mem_neighborFinset b o₁).mp (Finset.mem_inter.mp ho₁).1).symm
        ((w.G'.mem_neighborFinset b o₂).mp (Finset.mem_inter.mp ho₂).1).symm
        (by have := Finset.card_le_card (sub10 (o := o₁)); omega)
        (by have := Finset.card_le_card (sub10 (o := o₂)); omega)
    have hdc := double_count_nbrs_le w O_2 (S01_set w)
    have hleft : O_2.card ≤ ∑ o ∈ O_2, (w.G'.neighborFinset o ∩ S01_set w).card := by
      calc O_2.card = ∑ _o ∈ O_2, 1 := by simp
        _ ≤ ∑ o ∈ O_2, (w.G'.neighborFinset o ∩ S01_set w).card := Finset.sum_le_sum hcard_pos_01
    have hright : ∑ b ∈ S01_set w, (w.G'.neighborFinset b ∩ O_2).card ≤ 2 := by
      calc ∑ b ∈ S01_set w, (w.G'.neighborFinset b ∩ O_2).card
          ≤ ∑ _b ∈ S01_set w, 1 := Finset.sum_le_sum huniq_b
        _ = (S01_set w).card := by simp
        _ = 2 := hk01
    omega
  have hO1_spec : ∀ o ∈ O_1, S01_set w ⊆ w.G'.neighborFinset o ∧ (w.G'.neighborFinset o ∩ S10_set w).card = 1 := by
    intro o ho
    have h1 := hiso_degS (Finset.mem_filter.mp ho).1
    have hle1 := (Finset.mem_filter.mp ho).2
    have hsp := hsplit_S o
    have h01_le2 : (w.G'.neighborFinset o ∩ S01_set w).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have h01_eq2 : (w.G'.neighborFinset o ∩ S01_set w).card = 2 := by omega
    have heq : w.G'.neighborFinset o ∩ S01_set w = S01_set w :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact ⟨fun x hx => by
      have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := by rw [heq]; exact hx
      exact (Finset.mem_inter.mp hm).1, by omega⟩
  have hO1_le2 : O_1.card ≤ 2 := by
    by_contra hgt2
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S01_set w).card)
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < O_1.card)
    have hrem : 0 < ((O_1.erase o₁).erase o₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, ho₂⟩),
          Finset.card_erase_of_mem ho₁]; omega
    obtain ⟨o₃, ho3_er⟩ := Finset.card_pos.mp hrem
    have ho32 := (Finset.mem_erase.mp ho3_er).1
    have ho31 := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).1
    have ho₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).2
    have ho1O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₁).1).1
    have ho2O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₂).1).1
    have ho3O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₃).1).1
    have hsp1 := hO1_spec o₁ ho₁; have hsp2 := hO1_spec o₂ ho₂; have hsp3 := hO1_spec o₃ ho₃
    obtain ⟨a₁, ha₁_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₁ ∩ S10_set w).card)
    have ha1_10 := (Finset.mem_inter.mp ha₁_in).2
    have ha1_eq_all : ∀ {o : Fin w.n'}, o ∈ O_1 → o ≠ o₁ → a₁ ∈ w.G'.neighborFinset o ∩ S10_set w := by
      intro o ho hne
      have hoO := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1
      have hsp := hO1_spec o ho
      obtain ⟨a, ha_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o ∩ S10_set w).card)
      have ha10 := (Finset.mem_inter.mp ha_in).2
      have h_eq : a = a₁ := by
        have hsub0 : ∀ {u x : Fin w.n'}, (w.G'.neighborFinset u ∩ S10_set w).card = 1 →
            x ∈ w.G'.neighborFinset u ∩ S10_set w →
            ((w.G'.neighborFinset u ∩ w.G'.neighborFinset v0) ∩ S_set w).erase b₁ = {x} := by
          intro u x hcard1 hxm
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y hy => ?_⟩
          · have hx10 := (Finset.mem_inter.mp hxm).2
            have hne_b : x ≠ b₁ := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hx10 (h ▸ hb₁)
            exact Finset.mem_erase.mpr ⟨hne_b, Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxm).1,
                (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
               (Finset.mem_filter.mp hx10).1⟩⟩
          · have hyS := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2
            have hyN := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1).1
            have hy0 := (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1).2
            have hy10 : y ∈ w.G'.neighborFinset u ∩ S10_set w := by
              rcases S_set_mem_partition w hyS with hy11 | hy10 | hy01
              · exfalso; have := Finset.card_pos.mpr ⟨y, hy11⟩; omega
              · exact Finset.mem_inter.mpr ⟨hyN, hy10⟩
              · exfalso; exact (Finset.mem_filter.mp hy01).2.1 ((w.G'.mem_neighborFinset v0 y).mp hy0)
            have hu_eq : w.G'.neighborFinset u ∩ S10_set w = {x} :=
              Finset.eq_singleton_iff_unique_mem.mpr ⟨hxm, fun z hz => by
                by_contra hzx
                have := Finset.one_lt_card.mpr ⟨z, hz, x, hxm, hzx⟩; omega⟩
            rw [hu_eq, Finset.mem_singleton] at hy10; exact hy10
        have hd0 := c6free_common_S_nbr_anchor_dichotomy w hC6 hv0_lt hoO ho1O hne
          (Finset.mem_filter.mp hb₁).1
          ((w.G'.mem_neighborFinset o b₁).mp (hsp.1 hb₁))
          ((w.G'.mem_neighborFinset o₁ b₁).mp (hsp1.1 hb₁))
        rw [hsub0 hsp.2 ha_in, hsub0 hsp1.2 ha₁_in] at hd0
        rcases hd0 with hE1 | hE2 | ⟨u, hu1, hu2⟩
        · exact absurd hE1 (Finset.singleton_ne_empty a)
        · exact absurd hE2 (Finset.singleton_ne_empty a₁)
        · exact (Finset.singleton_inj.mp (hu1.trans hu2.symm))
      rw [← h_eq]; exact ha_in
    have ha1_2 := ha1_eq_all ho₂ ho12.symm
    have ha1_3 := ha1_eq_all ho₃ ho31
    exact c6free_no_O3_S3_cycle w hC6 ho1O ho2O ho3O ho12 ho31.symm ho32.symm
      (Finset.mem_filter.mp ha1_10).1 (Finset.mem_filter.mp hb₁).1 (Finset.mem_filter.mp hb₂).1
      (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha1_10 (h ▸ hb₁))
      (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha1_10 (h ▸ hb₂))
      hb12
      ((w.G'.mem_neighborFinset o₁ a₁).mp (Finset.mem_inter.mp ha₁_in).1)
      ((w.G'.mem_neighborFinset o₂ a₁).mp (Finset.mem_inter.mp ha1_2).1).symm
      ((w.G'.mem_neighborFinset o₂ b₂).mp (hsp2.1 hb₂))
      ((w.G'.mem_neighborFinset o₃ b₂).mp (hsp3.1 hb₂)).symm
      ((w.G'.mem_neighborFinset o₃ b₁).mp (hsp3.1 hb₁))
      ((w.G'.mem_neighborFinset o₁ b₁).mp (hsp1.1 hb₁)).symm
  have hO1_O2_excl : O_1.Nonempty → O_2.card = 0 := by
    rintro ⟨o₁, ho₁⟩
    by_contra h2_pos
    obtain ⟨o₂, ho₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2_pos)
    have ho1O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₁).1).1
    have ho2O := (Finset.mem_filter.mp (Finset.mem_filter.mp ho₂).1).1
    have hne21 : o₂ ≠ o₁ := fun h => by
      have a1 := (Finset.mem_filter.mp ho₁).2; have a2 := (Finset.mem_filter.mp ho₂).2; rw [h] at a2; omega
    have hsp1 := hO1_spec o₁ ho₁
    have hd2 := hiso_degS (Finset.mem_filter.mp ho₂).1
    have h10_2 := (Finset.mem_filter.mp ho₂).2
    have hspS2 := hsplit_S o₂
    obtain ⟨b, hb_in⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₂ ∩ S01_set w).card)
    have hb01 := (Finset.mem_inter.mp hb_in).2
    have ho2b := (w.G'.mem_neighborFinset o₂ b).mp (Finset.mem_inter.mp hb_in).1
    have ho1b := (w.G'.mem_neighborFinset o₁ b).mp (hsp1.1 hb01)
    have sub10_er : ∀ {o : Fin w.n'}, w.G'.neighborFinset o ∩ S10_set w ⊆
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase b := fun {o} x hx => by
      have hx10 := (Finset.mem_inter.mp hx).2
      exact Finset.mem_erase.mpr
        ⟨fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hx10 (h ▸ hb01),
         Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
           ⟨(Finset.mem_inter.mp hx).1, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
          (Finset.mem_filter.mp hx10).1⟩⟩
    exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt ho2O ho1O hne21 (Finset.mem_filter.mp hb01).1
      ho2b ho1b
      (by have := Finset.card_le_card (sub10_er (o := o₂)); omega)
      (by have := Finset.card_le_card (sub10_er (o := o₁)); omega)
  have hO12_le2 : (O_2 ∪ O_1).card ≤ 2 := by
    by_cases h1 : O_1.Nonempty
    · have h20 := hO1_O2_excl h1
      have := Finset.card_union_le O_2 O_1; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at h1
      have h10 : O_1.card = 0 := by rw [h1, Finset.card_empty]
      have := Finset.card_union_le O_2 O_1; omega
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
    have hO3p_0 : O_3p.card = 0 := by
      by_contra h3p_pos
      obtain ⟨o₃, ho₃⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h3p_pos)
      have ho3_iso := (Finset.mem_filter.mp ho₃).1
      have ho3O := (Finset.mem_filter.mp ho3_iso).1
      have hd3 := (Finset.mem_filter.mp ho₃).2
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
      have hm1_10_c : 2 ≤ (w.G'.neighborFinset m₁ ∩ S10_set w).card := by
        rw [hsub10_eq hm_in_10.1]; exact hmS1
      have hm2_10_c : 2 ≤ (w.G'.neighborFinset m₂ ∩ S10_set w).card := by
        rw [hsub10_eq hm_in_10.2]; exact hmS2
      have hinter : (((w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w)) ∩
          (w.G'.neighborFinset o₃ ∩ S10_set w)).Nonempty := by
        have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset hm_in_10.1 hm_in_10.2)
          (Finset.inter_subset_right : w.G'.neighborFinset o₃ ∩ S10_set w ⊆ S10_set w))
        have hie := Finset.card_union_add_card_inter
          ((w.G'.neighborFinset m₁ ∩ S_set w) ∪ (w.G'.neighborFinset m₂ ∩ S_set w))
          (w.G'.neighborFinset o₃ ∩ S10_set w)
        rw [Finset.card_union_of_disjoint hdisjm] at hie
        exact Finset.card_pos.mp (by omega)
      obtain ⟨c, hc⟩ := hinter
      have hc12 := Finset.mem_union.mp (Finset.mem_inter.mp hc).1
      have hc3 := (Finset.mem_inter.mp hc).2
      have hc10 := (Finset.mem_inter.mp hc3).2
      have ho3c := (w.G'.mem_neighborFinset o₃ c).mp (Finset.mem_inter.mp hc3).1
      rcases hc12 with hc1 | hc2
      · exact no2_in_S10_v0 ho3O hm1O ho3_not_m1 hc10 ho3c
          ((w.G'.mem_neighborFinset m₁ c).mp (Finset.mem_inter.mp hc1).1) hd3 hm1_10_c
      · exact no2_in_S10_v0 ho3O hm2O ho3_not_m2 hc10 ho3c
          ((w.G'.mem_neighborFinset m₂ c).mp (Finset.mem_inter.mp hc2).1) hd3 hm2_10_c
    omega

theorem e2_r9_142 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (h11 : w.k11 = 1) (h10 : w.k10 = 4) (h01 : w.k01 = 2) :
    (O_set w.toReducedWitness).card ≤ 3 :=
  e2_r9_142_rw w.toReducedWitness hC6 hr9
    (by rw [S11_card_pw w, h11]) (by rw [S10_card_pw w, h10]) (by rw [S01_card_pw w, h01])

theorem e2_r9_052 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (h11 : w.k11 = 0) (h10 : w.k10 = 5) (h01 : w.k01 = 2) :
    (O_set w.toReducedWitness).card ≤ 4 :=
  e2_r9_052_rw w.toReducedWitness hC6 hr9
    (by rw [S11_card_pw w, h11]) (by rw [S10_card_pw w, h10]) (by rw [S01_card_pw w, h01])

end

end D6