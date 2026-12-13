module

public import D6.E2Helpers_D6

/-!
# D6.E2Bounds_r9_A

Post-`(e1)` `(e2-r9)` outside-size caps for `r₀ = 9` with `k11 ≥ 1` (`Δ = 6, T = 21`):
* `(3, 2, 2) → |O| = 0`
* `(2, 3, 2) → |O| ≤ 1`
* `(1, 3, 3) → |O| ≤ 2`
* `(1, 4, 2) → |O| ≤ 3`
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

lemma c6free_no_anchor0_S_x_o_b {T : ℕ} (w : ReducedWitness 6 T) (hC6 : C6Free w.G')
    {y x b o : Fin w.n'} (hy : y ∈ S_set w) (hx : x ∈ S_set w) (hb : b ∈ S_set w)
    (hyx : y ≠ x) (hyb : y ≠ b) (hxb : x ≠ b) (ho : o ∈ O_set w)
    (h0y : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ y)
    (hyx_adj : w.G'.Adj y x) (hxo : w.G'.Adj x o) (hob : w.G'.Adj o b)
    (hb1 : w.G'.Adj b ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) : False := by
  have hr₀ := w.hr₀_ge
  have h0_lt : 0 < w.n' := by have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have h01 : w.G'.Adj v0 v1 := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)
  have hy_b := mem_S_set.mp hy; have hx_b := mem_S_set.mp hx; have hb_b := mem_S_set.mp hb
  have ho_b := mem_O_set.mp ho
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
    hyx
    (Fin.ne_of_val_ne (by omega))
    hyb
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    hxb
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    h0y hyx_adj hxo hob hb1 h01.symm

lemma c6free_no_anchor1_S_x_o_a {T : ℕ} (w : ReducedWitness 6 T) (hC6 : C6Free w.G')
    {y x a o : Fin w.n'} (hy : y ∈ S_set w) (hx : x ∈ S_set w) (ha : a ∈ S_set w)
    (hyx : y ≠ x) (hya : y ≠ a) (hxa : x ≠ a) (ho : o ∈ O_set w)
    (h1y : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ y)
    (hyx_adj : w.G'.Adj y x) (hxo : w.G'.Adj x o) (hoa : w.G'.Adj o a)
    (ha0 : w.G'.Adj a ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) : False := by
  have hr₀ := w.hr₀_ge
  have h0_lt : 0 < w.n' := by have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have h01 : w.G'.Adj v0 v1 := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)
  have hy_b := mem_S_set.mp hy; have hx_b := mem_S_set.mp hx; have ha_b := mem_S_set.mp ha
  have ho_b := mem_O_set.mp ho
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
    hyx
    (Fin.ne_of_val_ne (by omega))
    hya
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by omega))
    hxa
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    h1y hyx_adj hxo hoa ha0 h01

lemma nbr_S_split_card_r9 {Δ T : ℕ} (w : ReducedWitness Δ T) (o : Fin w.n') :
    (w.G'.neighborFinset o ∩ S_set w).card =
      (w.G'.neighborFinset o ∩ S11_set w).card +
      (w.G'.neighborFinset o ∩ S10_set w).card +
      (w.G'.neighborFinset o ∩ S01_set w).card := by
  have hunion : ((w.G'.neighborFinset o ∩ S11_set w) ∪ (w.G'.neighborFinset o ∩ S10_set w)) ∪
      (w.G'.neighborFinset o ∩ S01_set w) = w.G'.neighborFinset o ∩ S_set w := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ((⟨hN, h⟩ | ⟨hN, h⟩) | ⟨hN, h⟩) <;> exact ⟨hN, (Finset.mem_filter.mp h).1⟩
    · rintro ⟨hN, hS⟩
      rcases S_set_mem_partition w hS with h | h | h
      · exact Or.inl (Or.inl ⟨hN, h⟩)
      · exact Or.inl (Or.inr ⟨hN, h⟩)
      · exact Or.inr ⟨hN, h⟩
  have d12 : Disjoint (w.G'.neighborFinset o ∩ S11_set w) (w.G'.neighborFinset o ∩ S10_set w) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.disjoint_left.mp (S11_disjoint_S10 w) (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have d13 : Disjoint (w.G'.neighborFinset o ∩ S11_set w) (w.G'.neighborFinset o ∩ S01_set w) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.disjoint_left.mp (S11_disjoint_S01 w) (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  have d23 : Disjoint (w.G'.neighborFinset o ∩ S10_set w) (w.G'.neighborFinset o ∩ S01_set w) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.disjoint_left.mp (S10_disjoint_S01 w) (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
  rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
      Finset.card_union_of_disjoint d12]

lemma r9_no_two_anchor_sub {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {z o₁ o₂ c : Fin w.n'} (hz : z.1 < 2)
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (hne : o₁ ≠ o₂)
    (hc : c ∈ S_set w) (ho1c : w.G'.Adj o₁ c) (ho2c : w.G'.Adj o₂ c)
    (hz1 : w.G'.neighborFinset o₁ ∩ S_set w ⊆ w.G'.neighborFinset z)
    (hz2 : w.G'.neighborFinset o₂ ∩ S_set w ⊆ w.G'.neighborFinset z)
    (hd1 : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card)
    (hd2 : 2 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card) : False := by
  have sub_er : ∀ {o : Fin w.n'}, w.G'.neighborFinset o ∩ S_set w ⊆ w.G'.neighborFinset z →
      (w.G'.neighborFinset o ∩ S_set w).erase c ⊆
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset z) ∩ S_set w).erase c := by
    intro o hsub x hx
    have hx' := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx'.2).1, hsub hx'.2⟩,
       (Finset.mem_inter.mp hx'.2).2⟩⟩
  have hc1 : c ∈ w.G'.neighborFinset o₁ ∩ S_set w :=
    Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₁ c).mpr ho1c, hc⟩
  have hc2 : c ∈ w.G'.neighborFinset o₂ ∩ S_set w :=
    Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ c).mpr ho2c, hc⟩
  have her1 := Finset.card_erase_add_one hc1
  have her2 := Finset.card_erase_add_one hc2
  exact c6free_shared_S_anchor_card_lt w hC6 hz ho₁ ho₂ hne hc ho1c ho2c
    (by have := Finset.card_le_card (sub_er hz1); omega)
    (by have := Finset.card_le_card (sub_er hz2); omega)

lemma disj_S01_sub_v0 {Δ T : ℕ} (w : ReducedWitness Δ T) {o : Fin w.n'}
    (hdisj : Disjoint (w.G'.neighborFinset o) (S01_set w)) :
    w.G'.neighborFinset o ∩ S_set w ⊆
      w.G'.neighborFinset ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ := by
  intro x hx
  have hxN := (Finset.mem_inter.mp hx).1
  have hxS := (Finset.mem_inter.mp hx).2
  rw [w.G'.mem_neighborFinset]
  rcases S_set_mem_partition w hxS with h11 | h10 | h01
  · exact (Finset.mem_filter.mp h11).2.1
  · exact (Finset.mem_filter.mp h10).2.1
  · exact absurd h01 (Finset.disjoint_left.mp hdisj hxN)

lemma disj_S10_sub_v1 {Δ T : ℕ} (w : ReducedWitness Δ T) {o : Fin w.n'}
    (hdisj : Disjoint (w.G'.neighborFinset o) (S10_set w)) :
    w.G'.neighborFinset o ∩ S_set w ⊆
      w.G'.neighborFinset ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ := by
  intro x hx
  have hxN := (Finset.mem_inter.mp hx).1
  have hxS := (Finset.mem_inter.mp hx).2
  rw [w.G'.mem_neighborFinset]
  rcases S_set_mem_partition w hxS with h11 | h10 | h01
  · exact (Finset.mem_filter.mp h11).2.2
  · exact absurd h10 (Finset.disjoint_left.mp hdisj hxN)
  · exact (Finset.mem_filter.mp h01).2.2

private lemma r9_no_O_edge_of_sides_le3 (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (h10 : (S10_set w).card ≤ 3) (h01 : (S01_set w).card ≤ 3)
    {o : Fin w.n'} (ho : o ∈ O_set w) :
    (w.G'.neighborFinset o ∩ O_set w).card = 0 := by
  by_contra hne0
  obtain ⟨o', ho'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
  have ho'O := (Finset.mem_inter.mp ho').2
  have hoo' := (w.G'.mem_neighborFinset o o').mp (Finset.mem_inter.mp ho').1
  obtain ⟨hS1, hS2, hdisj, hside⟩ := c6free_r9_O_edge_props w hC6 hr9 ho ho'O hoo'
  rcases hside with hs10 | hs01
  · have hsub : (w.G'.neighborFinset o ∩ S_set w) ∪ (w.G'.neighborFinset o' ∩ S_set w) ⊆ S10_set w := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hs10 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
          (Finset.mem_inter.mp hx).2⟩)
      · exact hs10 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
          (Finset.mem_inter.mp hx).2⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  · have hsub : (w.G'.neighborFinset o ∩ S_set w) ∪ (w.G'.neighborFinset o' ∩ S_set w) ⊆ S01_set w := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hs01 (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
          (Finset.mem_inter.mp hx).2⟩)
      · exact hs01 (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
          (Finset.mem_inter.mp hx).2⟩)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega

private lemma e2_r9_133_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hk11 : (S11_set w).card = 1) (hk10 : (S10_set w).card = 3)
    (hk01 : (S01_set w).card = 3) :
    (O_set w).card ≤ 2 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (S11_set w).card)
  let P0 : Fin w.n' → Prop := fun o =>
    Disjoint (w.G'.neighborFinset o) (S01_set w) ∧
    2 ≤ (w.G'.neighborFinset o ∩ S10_set w).card ∧
    3 ≤ (w.G'.neighborFinset o ∩ S_set w).card
  let P1 : Fin w.n' → Prop := fun o =>
    Disjoint (w.G'.neighborFinset o) (S10_set w) ∧
    2 ≤ (w.G'.neighborFinset o ∩ S01_set w).card ∧
    3 ≤ (w.G'.neighborFinset o ∩ S_set w).card
  have hsplit : ∀ o ∈ O_set w, P0 o ∨ P1 o := by
    intro o ho
    have hnoO := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho
    have hmin := reduced_min_degree w o; have hspO := deg_O_split w ho; have hspS := nbr_S_split_card_r9 w o
    have h11_le1 : (w.G'.neighborFinset o ∩ S11_set w).card ≤ 1 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have hno_both : ¬ ((w.G'.neighborFinset o ∩ S10_set w).Nonempty ∧
        (w.G'.neighborFinset o ∩ S01_set w).Nonempty) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha10 := (Finset.mem_inter.mp ha).2; have hb01 := (Finset.mem_inter.mp hb).2
      exact c6free_no_bridge_S w hC6 (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hb01).1
        (Finset.mem_filter.mp hx₁).1
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb01))
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hx₁) ha10)
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hx₁) hb01)
        ho (Finset.mem_filter.mp ha10).2.1
        ((w.G'.mem_neighborFinset o a).mp (Finset.mem_inter.mp ha).1).symm
        ((w.G'.mem_neighborFinset o b).mp (Finset.mem_inter.mp hb).1)
        (Finset.mem_filter.mp hb01).2.2.symm
        (Finset.mem_filter.mp hx₁).2.2 (Finset.mem_filter.mp hx₁).2.1.symm
    by_cases h01_0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0
    · refine Or.inl ⟨?_, by omega, by omega⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp h01_0] at hm; exact Finset.notMem_empty x hm
    · have h10_0 : (w.G'.neighborFinset o ∩ S10_set w).card = 0 := by
        by_contra h10_pos
        exact hno_both ⟨Finset.card_pos.mp (Nat.pos_of_ne_zero h10_pos),
          Finset.card_pos.mp (Nat.pos_of_ne_zero h01_0)⟩
      refine Or.inr ⟨?_, by omega, by omega⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset o ∩ S10_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp h10_0] at hm; exact Finset.notMem_empty x hm
  have hno2_P0 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → P0 o₁ → P0 o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨hdj1, h21, h31⟩ ⟨hdj2, h22, h32⟩
    have hinter : ((w.G'.neighborFinset o₁ ∩ S10_set w) ∩ (w.G'.neighborFinset o₂ ∩ S10_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (w.G'.neighborFinset o₁ ∩ S10_set w) ∪ (w.G'.neighborFinset o₂ ∩ S10_set w) ⊆ S10_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S10_set w)
        (w.G'.neighborFinset o₂ ∩ S10_set w)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter
    have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
    exact r9_no_two_anchor_sub w hC6 hv0_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
      ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
      ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
      (disj_S01_sub_v0 w hdj1) (disj_S01_sub_v0 w hdj2) h31 (by omega)
  have hno2_P1 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → P1 o₁ → P1 o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨hdj1, h21, h31⟩ ⟨hdj2, h22, h32⟩
    have hinter : ((w.G'.neighborFinset o₁ ∩ S01_set w) ∩ (w.G'.neighborFinset o₂ ∩ S01_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (w.G'.neighborFinset o₁ ∩ S01_set w) ∪ (w.G'.neighborFinset o₂ ∩ S01_set w) ⊆ S01_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S01_set w)
        (w.G'.neighborFinset o₂ ∩ S01_set w)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter
    have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
    exact r9_no_two_anchor_sub w hC6 hv1_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
      ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
      ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
      (disj_S10_sub_v1 w hdj1) (disj_S10_sub_v1 w hdj2) h31 (by omega)
  by_contra hgt2
  obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (O_set w).card)
  have hrem : 0 < (((O_set w).erase o₁).erase o₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, ho₂⟩),
        Finset.card_erase_of_mem ho₁]; omega
  obtain ⟨o₃, ho3_er⟩ := Finset.card_pos.mp hrem
  have ho32 := (Finset.mem_erase.mp ho3_er).1
  have ho31 := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).1
  have ho₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).2
  rcases hsplit o₁ ho₁ with h1 | h1 <;> rcases hsplit o₂ ho₂ with h2 | h2 <;>
  rcases hsplit o₃ ho₃ with h3 | h3
  · exact hno2_P0 ho₁ ho₂ ho12 h1 h2
  · exact hno2_P0 ho₁ ho₂ ho12 h1 h2
  · exact hno2_P0 ho₁ ho₃ ho31.symm h1 h3
  · exact hno2_P1 ho₂ ho₃ ho32.symm h2 h3
  · exact hno2_P0 ho₂ ho₃ ho32.symm h2 h3
  · exact hno2_P1 ho₁ ho₃ ho31.symm h1 h3
  · exact hno2_P1 ho₁ ho₂ ho12 h1 h2
  · exact hno2_P1 ho₁ ho₂ ho12 h1 h2

private lemma e2_r9_232_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hk11 : (S11_set w).card = 2) (hk10 : (S10_set w).card = 3)
    (hk01 : (S01_set w).card = 2) :
    (O_set w).card ≤ 1 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (S11_set w).card)
  let T0 : Fin w.n' → Prop := fun o =>
    Disjoint (w.G'.neighborFinset o) (S01_set w) ∧
    2 ≤ (w.G'.neighborFinset o ∩ S10_set w).card ∧
    3 ≤ (w.G'.neighborFinset o ∩ S_set w).card
  let T1 : Fin w.n' → Prop := fun o =>
    Disjoint (w.G'.neighborFinset o) (S10_set w) ∧
    S01_set w ⊆ w.G'.neighborFinset o ∧
    (w.G'.neighborFinset o ∩ S11_set w).card = 1 ∧
    w.G'.degree o = 3
  have hO_part : ∀ o ∈ O_set w, T0 o ∨ T1 o := by
    intro o ho
    have hnoO := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho
    have hmin := reduced_min_degree w o; have hspO := deg_O_split w ho; have hspS := nbr_S_split_card_r9 w o
    have h11_le2 : (w.G'.neighborFinset o ∩ S11_set w).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have h10_le3 : (w.G'.neighborFinset o ∩ S10_set w).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have h01_le2 : (w.G'.neighborFinset o ∩ S01_set w).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have hno_both : ¬ ((w.G'.neighborFinset o ∩ S10_set w).Nonempty ∧
        (w.G'.neighborFinset o ∩ S01_set w).Nonempty) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha10 := (Finset.mem_inter.mp ha).2; have hb01 := (Finset.mem_inter.mp hb).2
      exact c6free_no_bridge_S w hC6 (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hb01).1
        (Finset.mem_filter.mp hx₁).1
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb01))
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hx₁) ha10)
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hx₁) hb01)
        ho (Finset.mem_filter.mp ha10).2.1
        ((w.G'.mem_neighborFinset o a).mp (Finset.mem_inter.mp ha).1).symm
        ((w.G'.mem_neighborFinset o b).mp (Finset.mem_inter.mp hb).1)
        (Finset.mem_filter.mp hb01).2.2.symm
        (Finset.mem_filter.mp hx₁).2.2 (Finset.mem_filter.mp hx₁).2.1.symm
    have hno_2s11_a : 2 ≤ (w.G'.neighborFinset o ∩ S11_set w).card →
        (w.G'.neighborFinset o ∩ S10_set w).Nonempty → False := by
      intro h2 ⟨a, ha⟩
      obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (by omega : 1 < (w.G'.neighborFinset o ∩ S11_set w).card)
      have hy1_11 := (Finset.mem_inter.mp hy₁).2; have hy2_11 := (Finset.mem_inter.mp hy₂).2
      have ha10 := (Finset.mem_inter.mp ha).2
      exact c6free_no_bridge_S w hC6 (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hy1_11).1
        (Finset.mem_filter.mp hy2_11).1
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hy1_11) ha10)
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hy2_11) ha10)
        hyne ho (Finset.mem_filter.mp ha10).2.1
        ((w.G'.mem_neighborFinset o a).mp (Finset.mem_inter.mp ha).1).symm
        ((w.G'.mem_neighborFinset o y₁).mp (Finset.mem_inter.mp hy₁).1)
        (Finset.mem_filter.mp hy1_11).2.2.symm
        (Finset.mem_filter.mp hy2_11).2.2 (Finset.mem_filter.mp hy2_11).2.1.symm
    have hno_2s11_b : 2 ≤ (w.G'.neighborFinset o ∩ S11_set w).card →
        (w.G'.neighborFinset o ∩ S01_set w).Nonempty → False := by
      intro h2 ⟨b, hb⟩
      obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (by omega : 1 < (w.G'.neighborFinset o ∩ S11_set w).card)
      have hy1_11 := (Finset.mem_inter.mp hy₁).2; have hy2_11 := (Finset.mem_inter.mp hy₂).2
      have hb01 := (Finset.mem_inter.mp hb).2
      exact c6free_no_bridge_S w hC6 (Finset.mem_filter.mp hy1_11).1 (Finset.mem_filter.mp hb01).1
        (Finset.mem_filter.mp hy2_11).1
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hy1_11) hb01)
        hyne (Ne.symm fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hy2_11) hb01)
        ho (Finset.mem_filter.mp hy1_11).2.1
        ((w.G'.mem_neighborFinset o y₁).mp (Finset.mem_inter.mp hy₁).1).symm
        ((w.G'.mem_neighborFinset o b).mp (Finset.mem_inter.mp hb).1)
        (Finset.mem_filter.mp hb01).2.2.symm
        (Finset.mem_filter.mp hy2_11).2.2 (Finset.mem_filter.mp hy2_11).2.1.symm
    by_cases h10_pos : 0 < (w.G'.neighborFinset o ∩ S10_set w).card
    · have h01_0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0 := by
        by_contra h01_pos
        exact hno_both ⟨Finset.card_pos.mp h10_pos, Finset.card_pos.mp (Nat.pos_of_ne_zero h01_pos)⟩
      have h11_lt2 : (w.G'.neighborFinset o ∩ S11_set w).card < 2 := by
        by_contra hge2; exact hno_2s11_a (by omega) (Finset.card_pos.mp h10_pos)
      refine Or.inl ⟨?_, by omega, by omega⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp h01_0] at hm; exact Finset.notMem_empty x hm
    · have h10_0 : (w.G'.neighborFinset o ∩ S10_set w).card = 0 := by omega
      have h01_pos : 0 < (w.G'.neighborFinset o ∩ S01_set w).card := by omega
      have h11_lt2 : (w.G'.neighborFinset o ∩ S11_set w).card < 2 := by
        by_contra hge2; exact hno_2s11_b (by omega) (Finset.card_pos.mp h01_pos)
      have heq01 : w.G'.neighborFinset o ∩ S01_set w = S01_set w :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      refine Or.inr ⟨?_, fun x hx => by
        have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := by rw [heq01]; exact hx
        exact (Finset.mem_inter.mp hm).1, by omega, by omega⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset o ∩ S10_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp h10_0] at hm; exact Finset.notMem_empty x hm
  have hno2_T0 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → T0 o₁ → T0 o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨hdj1, h21, h31⟩ ⟨hdj2, h22, h32⟩
    have hinter : ((w.G'.neighborFinset o₁ ∩ S10_set w) ∩ (w.G'.neighborFinset o₂ ∩ S10_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (w.G'.neighborFinset o₁ ∩ S10_set w) ∪ (w.G'.neighborFinset o₂ ∩ S10_set w) ⊆ S10_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S10_set w)
        (w.G'.neighborFinset o₂ ∩ S10_set w)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter
    have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
    exact r9_no_two_anchor_sub w hC6 hv0_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
      ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
      ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
      (disj_S01_sub_v0 w hdj1) (disj_S01_sub_v0 w hdj2) h31 (by omega)
  have hno2_T1 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → T1 o₁ → T1 o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨hdj1, hsub1, _, hdeg1⟩ ⟨hdj2, hsub2, _, hdeg2⟩
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (S01_set w).card)
    have hd1 : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by
      have := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₁
      have := deg_O_split w ho₁; omega
    have hd2 : 3 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by
      have := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₂
      have := deg_O_split w ho₂; omega
    exact r9_no_two_anchor_sub w hC6 hv1_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp hb₁).1
      ((w.G'.mem_neighborFinset o₁ b₁).mp (hsub1 hb₁))
      ((w.G'.mem_neighborFinset o₂ b₁).mp (hsub2 hb₁))
      (disj_S10_sub_v1 w hdj1) (disj_S10_sub_v1 w hdj2) hd1 (by omega)
  have hT1_empty : ∀ o ∈ O_set w, T1 o → False := by
    intro o ho ⟨hdj10, hsub01, h11_1, hdeg_o⟩
    have ho_ge := mem_O_set.mp ho
    obtain ⟨s, hs2, hslt, hso_C⟩ := w.houtside_to_S o ho_ge
    have hso_adj : w.G'.Adj s o := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hso_C)
    have hs_S : s ∈ S_set w := mem_S_set.mpr ⟨hs2, hslt⟩
    have hmin_nb := w.hmin_nbhd s o hso_C
    have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset s) (w.G'.neighborFinset o)
    rw [w.G'.card_neighborFinset_eq_degree, w.G'.card_neighborFinset_eq_degree] at hie
    have hs_max := w.hmaxDeg s
    have hs_deg6 : w.G'.degree s = 6 := by omega
    have hinter0 : (w.G'.neighborFinset s ∩ w.G'.neighborFinset o).card = 0 := by omega
    have hinter_disj : Disjoint (w.G'.neighborFinset s) (w.G'.neighborFinset o) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset s ∩ w.G'.neighborFinset o := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp hinter0] at hm; exact Finset.notMem_empty x hm
    have hs_in_o : s ∈ w.G'.neighborFinset o := (w.G'.mem_neighborFinset o s).mpr hso_adj.symm
    have hO_le2_sub : ((O_set w).erase o).card ≤ 1 := by
      by_contra hgt1
      obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((O_set w).erase o).card)
      have hu1O := (Finset.mem_erase.mp hu₁).2; have hu2O := (Finset.mem_erase.mp hu₂).2
      rcases hO_part u₁ hu1O with hu1_0 | hu1_1 <;> rcases hO_part u₂ hu2O with hu2_0 | hu2_1
      · exact hno2_T0 hu1O hu2O hu12 hu1_0 hu2_0
      · exact hno2_T1 ho hu2O (Finset.mem_erase.mp hu₂).1.symm ⟨hdj10, hsub01, h11_1, hdeg_o⟩ hu2_1
      · exact hno2_T1 ho hu1O (Finset.mem_erase.mp hu₁).1.symm ⟨hdj10, hsub01, h11_1, hdeg_o⟩ hu1_1
      · exact hno2_T1 hu1O hu2O hu12 hu1_1 hu2_1
    have hno_other_T1 : ∀ o' ∈ O_set w, o' ≠ o → T0 o' := by
      intro o' ho' hne
      rcases hO_part o' ho' with h0 | h1
      · exact h0
      · exact absurd h1 (fun h => hno2_T1 ho ho' hne.symm ⟨hdj10, hsub01, h11_1, hdeg_o⟩ h)
    rcases S_set_mem_partition w hs_S with hs11 | hs10 | hs01
    · obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (S01_set w).card)
      have hno_10 : ∀ a ∈ S10_set w, ¬ w.G'.Adj s a := by
        intro a ha hsa
        exact c6free_no_anchor0_S_x_o_b w hC6 (Finset.mem_filter.mp ha).1 hs_S
          (Finset.mem_filter.mp hb₁).1
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hs11) ha)
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha (h ▸ hb₁))
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hs11 (h ▸ hb₁))
          ho (Finset.mem_filter.mp ha).2.1 hsa.symm hso_adj
          ((w.G'.mem_neighborFinset o b₁).mp (hsub01 hb₁))
          (Finset.mem_filter.mp hb₁).2.2.symm
      have hno_s11 : ∀ x' ∈ (S11_set w).erase s, ¬ w.G'.Adj s x' := by
        intro x' hx' hsx'
        have hx'_ne := (Finset.mem_erase.mp hx').1
        have hx'11 := (Finset.mem_erase.mp hx').2
        exact c6free_no_anchor0_S_x_o_b w hC6 (Finset.mem_filter.mp hx'11).1 hs_S
          (Finset.mem_filter.mp hb₁).1 hx'_ne
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hx'11 (h ▸ hb₁))
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hs11 (h ▸ hb₁))
          ho (Finset.mem_filter.mp hx'11).2.1 hsx'.symm hso_adj
          ((w.G'.mem_neighborFinset o b₁).mp (hsub01 hb₁))
          (Finset.mem_filter.mp hb₁).2.2.symm
      have hsub_Ns : w.G'.neighborFinset s ⊆ ({v0, v1} : Finset (Fin w.n')) ∪ O_set w := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        have hne_sy : y ≠ s := (w.G'.ne_of_adj hsy).symm
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ ?_
          by_cases hy0 : y.1 = 0
          · have : y = v0 := Fin.ext hy0; simp [this]
          · have : y = v1 := Fin.ext (by dsimp [v1]; omega); simp [this]
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · exact absurd hsy (hno_s11 y (Finset.mem_erase.mpr ⟨hne_sy, hy11⟩))
            · exact absurd hsy (hno_10 y hy10)
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (hsub01 hy01)) False.elim
          · exact Finset.mem_union_right _ (mem_O_set.mpr (by omega))
      have hcard_le := Finset.card_le_card hsub_Ns
      have h1 := Finset.card_union_le ({v0, v1} : Finset (Fin w.n')) (O_set w)
      have hcp : ({v0, v1} : Finset (Fin w.n')).card = 2 :=
        Finset.card_pair (Fin.ne_of_val_ne (by change 0 ≠ 1; omega))
      have herO := Finset.card_erase_of_mem ho
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le; omega
    · exact absurd hs_in_o (Finset.disjoint_right.mp hdj10 hs10)
    · obtain ⟨x_o, hx_o⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o ∩ S11_set w).card)
      have hx_o11 := (Finset.mem_inter.mp hx_o).2
      have hno_10 : ∀ a ∈ S10_set w, ¬ w.G'.Adj s a := by
        intro a ha hsa
        have her01 : 0 < ((S01_set w).erase s).card := by rw [Finset.card_erase_of_mem hs01]; omega
        obtain ⟨b₂, hb₂_er⟩ := Finset.card_pos.mp her01
        have hbs := (Finset.mem_erase.mp hb₂_er).1
        have hb01 := (Finset.mem_erase.mp hb₂_er).2
        exact c6free_no_S01_o_S01_S10_cycle w hC6 (Finset.mem_filter.mp ha).1 hs_S
          (Finset.mem_filter.mp hb01).1
          (Ne.symm fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) (h ▸ ha) hs01)
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha (h ▸ hb01))
          hbs.symm ho (Finset.mem_filter.mp hb01).2.2
          ((w.G'.mem_neighborFinset o b₂).mp (hsub01 hb01)).symm
          hso_adj.symm hsa (Finset.mem_filter.mp ha).2.1.symm
      have hsub_Ns : w.G'.neighborFinset s ⊆
          {v1} ∪ ((S11_set w).erase x_o) ∪ {o} := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          by_cases hy1 : y.1 = 1
          · exact Finset.mem_singleton.mpr (Fin.ext hy1)
          · have hy0 : y = v0 := Fin.ext (by dsimp [v0]; omega)
            rw [hy0] at hsy; exact absurd hsy.symm (Finset.mem_filter.mp hs01).2.1
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · have hy_ne_xo : y ≠ x_o := fun h =>
                Finset.disjoint_left.mp hinter_disj hy (h ▸ (Finset.mem_inter.mp hx_o).1)
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy_ne_xo, hy11⟩))
            · exact absurd hsy (hno_10 y hy10)
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (hsub01 hy01)) False.elim
          · by_cases hyo : y = o
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hyo)
            · exact absurd hs01 (Finset.disjoint_left.mp (hno_other_T1 y (mem_O_set.mpr (by omega)) hyo).1
                ((w.G'.mem_neighborFinset y s).mpr hsy.symm))
      have h1 := Finset.card_union_le ({v1} ∪ (S11_set w).erase x_o) {o}
      have h2 := Finset.card_union_le ({v1} : Finset (Fin w.n')) ((S11_set w).erase x_o)
      have hcv1 : ({v1} : Finset (Fin w.n')).card = 1 := Finset.card_singleton v1
      have hco : ({o} : Finset (Fin w.n')).card = 1 := Finset.card_singleton o
      have her := Finset.card_erase_of_mem hx_o11
      have hcard_le := Finset.card_le_card hsub_Ns
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le; omega
  by_contra hgt1
  obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (O_set w).card)
  rcases hO_part o₁ ho₁ with h1 | h1
  · rcases hO_part o₂ ho₂ with h2 | h2
    · exact hno2_T0 ho₁ ho₂ ho12 h1 h2
    · exact hT1_empty o₂ ho₂ h2
  · exact hT1_empty o₁ ho₁ h1

private lemma e2_r9_322_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (hk11 : (S11_set w).card = 3) (hk10 : (S10_set w).card = 2)
    (hk01 : (S01_set w).card = 2) :
    (O_set w).card = 0 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (S11_set w).card)
  -- Type S11 (N(o) = S11), Type 0 (disj S01, degS≥3), Type 1 (disj S10, degS≥3)
  let TS : Fin w.n' → Prop := fun o =>
    Disjoint (w.G'.neighborFinset o) (S10_set w) ∧ Disjoint (w.G'.neighborFinset o) (S01_set w) ∧
    S11_set w ⊆ w.G'.neighborFinset o ∧ w.G'.degree o = 3
  let T0 : Fin w.n' → Prop := fun o =>
    Disjoint (w.G'.neighborFinset o) (S01_set w) ∧
    S10_set w ⊆ w.G'.neighborFinset o ∧
    (w.G'.neighborFinset o ∩ S11_set w).card = 1 ∧
    w.G'.degree o = 3
  let T1 : Fin w.n' → Prop := fun o =>
    Disjoint (w.G'.neighborFinset o) (S10_set w) ∧
    S01_set w ⊆ w.G'.neighborFinset o ∧
    (w.G'.neighborFinset o ∩ S11_set w).card = 1 ∧
    w.G'.degree o = 3
  have hO_part : ∀ o ∈ O_set w, TS o ∨ T0 o ∨ T1 o := by
    intro o ho
    have hnoO := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho
    have hmin := reduced_min_degree w o; have hspO := deg_O_split w ho; have hspS := nbr_S_split_card_r9 w o
    have h11_le3 : (w.G'.neighborFinset o ∩ S11_set w).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have h10_le2 : (w.G'.neighborFinset o ∩ S10_set w).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have h01_le2 : (w.G'.neighborFinset o ∩ S01_set w).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have hno_both : ¬ ((w.G'.neighborFinset o ∩ S10_set w).Nonempty ∧
        (w.G'.neighborFinset o ∩ S01_set w).Nonempty) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha10 := (Finset.mem_inter.mp ha).2; have hb01 := (Finset.mem_inter.mp hb).2
      exact c6free_no_bridge_S w hC6 (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hb01).1
        (Finset.mem_filter.mp hx₁).1
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb01))
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hx₁) ha10)
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hx₁) hb01)
        ho (Finset.mem_filter.mp ha10).2.1
        ((w.G'.mem_neighborFinset o a).mp (Finset.mem_inter.mp ha).1).symm
        ((w.G'.mem_neighborFinset o b).mp (Finset.mem_inter.mp hb).1)
        (Finset.mem_filter.mp hb01).2.2.symm
        (Finset.mem_filter.mp hx₁).2.2 (Finset.mem_filter.mp hx₁).2.1.symm
    have hno_2s11_a : 2 ≤ (w.G'.neighborFinset o ∩ S11_set w).card →
        (w.G'.neighborFinset o ∩ S10_set w).Nonempty → False := by
      intro h2 ⟨a, ha⟩
      obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (by omega : 1 < (w.G'.neighborFinset o ∩ S11_set w).card)
      have hy1_11 := (Finset.mem_inter.mp hy₁).2; have hy2_11 := (Finset.mem_inter.mp hy₂).2
      have ha10 := (Finset.mem_inter.mp ha).2
      exact c6free_no_bridge_S w hC6 (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hy1_11).1
        (Finset.mem_filter.mp hy2_11).1
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hy1_11) ha10)
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hy2_11) ha10)
        hyne ho (Finset.mem_filter.mp ha10).2.1
        ((w.G'.mem_neighborFinset o a).mp (Finset.mem_inter.mp ha).1).symm
        ((w.G'.mem_neighborFinset o y₁).mp (Finset.mem_inter.mp hy₁).1)
        (Finset.mem_filter.mp hy1_11).2.2.symm
        (Finset.mem_filter.mp hy2_11).2.2 (Finset.mem_filter.mp hy2_11).2.1.symm
    have hno_2s11_b : 2 ≤ (w.G'.neighborFinset o ∩ S11_set w).card →
        (w.G'.neighborFinset o ∩ S01_set w).Nonempty → False := by
      intro h2 ⟨b, hb⟩
      obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp (by omega : 1 < (w.G'.neighborFinset o ∩ S11_set w).card)
      have hy1_11 := (Finset.mem_inter.mp hy₁).2; have hy2_11 := (Finset.mem_inter.mp hy₂).2
      have hb01 := (Finset.mem_inter.mp hb).2
      exact c6free_no_bridge_S w hC6 (Finset.mem_filter.mp hy1_11).1 (Finset.mem_filter.mp hb01).1
        (Finset.mem_filter.mp hy2_11).1
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hy1_11) hb01)
        hyne (Ne.symm fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hy2_11) hb01)
        ho (Finset.mem_filter.mp hy1_11).2.1
        ((w.G'.mem_neighborFinset o y₁).mp (Finset.mem_inter.mp hy₁).1).symm
        ((w.G'.mem_neighborFinset o b).mp (Finset.mem_inter.mp hb).1)
        (Finset.mem_filter.mp hb01).2.2.symm
        (Finset.mem_filter.mp hy2_11).2.2 (Finset.mem_filter.mp hy2_11).2.1.symm
    by_cases h10_pos : 0 < (w.G'.neighborFinset o ∩ S10_set w).card
    · have h01_0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0 := by
        by_contra h01_pos
        exact hno_both ⟨Finset.card_pos.mp h10_pos, Finset.card_pos.mp (Nat.pos_of_ne_zero h01_pos)⟩
      have h11_lt2 : (w.G'.neighborFinset o ∩ S11_set w).card < 2 := by
        by_contra hge2; exact hno_2s11_a (by omega) (Finset.card_pos.mp h10_pos)
      have heq10 : w.G'.neighborFinset o ∩ S10_set w = S10_set w :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      refine Or.inr (Or.inl ⟨?_, fun x hx => by
        have hm : x ∈ w.G'.neighborFinset o ∩ S10_set w := by rw [heq10]; exact hx
        exact (Finset.mem_inter.mp hm).1, by omega, by omega⟩)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp h01_0] at hm; exact Finset.notMem_empty x hm
    · have h10_0 : (w.G'.neighborFinset o ∩ S10_set w).card = 0 := by omega
      have hdisj10 : Disjoint (w.G'.neighborFinset o) (S10_set w) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hm : x ∈ w.G'.neighborFinset o ∩ S10_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
        rw [Finset.card_eq_zero.mp h10_0] at hm; exact Finset.notMem_empty x hm
      by_cases h01_pos : 0 < (w.G'.neighborFinset o ∩ S01_set w).card
      · have h11_lt2 : (w.G'.neighborFinset o ∩ S11_set w).card < 2 := by
          by_contra hge2; exact hno_2s11_b (by omega) (Finset.card_pos.mp h01_pos)
        have heq01 : w.G'.neighborFinset o ∩ S01_set w = S01_set w :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact Or.inr (Or.inr ⟨hdisj10, fun x hx => by
          have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := by rw [heq01]; exact hx
          exact (Finset.mem_inter.mp hm).1, by omega, by omega⟩)
      · have h01_0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0 := by omega
        have heq11 : w.G'.neighborFinset o ∩ S11_set w = S11_set w :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        refine Or.inl ⟨hdisj10, ?_, fun x hx => by
          have hm : x ∈ w.G'.neighborFinset o ∩ S11_set w := by rw [heq11]; exact hx
          exact (Finset.mem_inter.mp hm).1, by omega⟩
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
        rw [Finset.card_eq_zero.mp h01_0] at hm; exact Finset.notMem_empty x hm
  have hno2_TS : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → TS o₁ → TS o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨hdj10_1, hdj01_1, hs1, hdeg1⟩ ⟨hdj10_2, hdj01_2, hs2, hdeg2⟩
    have hn1 : (w.G'.neighborFinset o₁ ∩ O_set w).card = 0 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₁
    have hn2 : (w.G'.neighborFinset o₂ ∩ O_set w).card = 0 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₂
    have hs1_c : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by have := deg_O_split w ho₁; omega
    have hs2_c : 2 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by have := deg_O_split w ho₂; omega
    exact r9_no_two_anchor_sub w hC6 hv0_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp hx₁).1
      ((w.G'.mem_neighborFinset o₁ x₁).mp (hs1 hx₁))
      ((w.G'.mem_neighborFinset o₂ x₁).mp (hs2 hx₁))
      (disj_S01_sub_v0 w hdj01_1) (disj_S01_sub_v0 w hdj01_2) hs1_c hs2_c
  have hno2_T0 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → T0 o₁ → T0 o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨hdj1, hs1, _, hdeg1⟩ ⟨hdj2, hs2, _, hdeg2⟩
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < (S10_set w).card)
    have hn1 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₁
    have hn2 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₂
    have hs1_c : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by have := deg_O_split w ho₁; omega
    have hs2_c : 2 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by have := deg_O_split w ho₂; omega
    exact r9_no_two_anchor_sub w hC6 hv0_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp ha₁).1
      ((w.G'.mem_neighborFinset o₁ a₁).mp (hs1 ha₁))
      ((w.G'.mem_neighborFinset o₂ a₁).mp (hs2 ha₁))
      (disj_S01_sub_v0 w hdj1) (disj_S01_sub_v0 w hdj2) hs1_c hs2_c
  have hno2_T1 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → T1 o₁ → T1 o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨hdj1, hs1, _, hdeg1⟩ ⟨hdj2, hs2, _, hdeg2⟩
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (S01_set w).card)
    have hn1 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₁
    have hn2 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₂
    have hs1_c : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by have := deg_O_split w ho₁; omega
    have hs2_c : 2 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by have := deg_O_split w ho₂; omega
    exact r9_no_two_anchor_sub w hC6 hv1_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp hb₁).1
      ((w.G'.mem_neighborFinset o₁ b₁).mp (hs1 hb₁))
      ((w.G'.mem_neighborFinset o₂ b₁).mp (hs2 hb₁))
      (disj_S10_sub_v1 w hdj1) (disj_S10_sub_v1 w hdj2) hs1_c hs2_c
  have hno_TS_T0 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → TS o₁ → T0 o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨_, hdj01_1, hs1, hdeg1⟩ ⟨hdj01_2, _, _, hdeg2⟩
    have hn1 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₁
    have hn2 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₂
    have hs1_c : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by have := deg_O_split w ho₁; omega
    have hs2_c : 2 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by have := deg_O_split w ho₂; omega
    have h11_2 : 0 < (w.G'.neighborFinset o₂ ∩ S11_set w).card := by omega
    obtain ⟨x_o, hx_o⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₂ ∩ S11_set w).card)
    have hx_o11 := (Finset.mem_inter.mp hx_o).2
    exact r9_no_two_anchor_sub w hC6 hv0_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp hx_o11).1
      ((w.G'.mem_neighborFinset o₁ x_o).mp (hs1 hx_o11))
      ((w.G'.mem_neighborFinset o₂ x_o).mp (Finset.mem_inter.mp hx_o).1)
      (disj_S01_sub_v0 w hdj01_1) (disj_S01_sub_v0 w hdj01_2) hs1_c hs2_c
  have hno_TS_T1 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → TS o₁ → T1 o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne ⟨hdj10_1, _, hs1, hdeg1⟩ ⟨hdj10_2, _, _, hdeg2⟩
    have hn1 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₁
    have hn2 := r9_no_O_edge_of_sides_le3 w hC6 hr9 (by omega) (by omega) ho₂
    have hs1_c : 3 ≤ (w.G'.neighborFinset o₁ ∩ S_set w).card := by have := deg_O_split w ho₁; omega
    have hs2_c : 2 ≤ (w.G'.neighborFinset o₂ ∩ S_set w).card := by have := deg_O_split w ho₂; omega
    obtain ⟨x_o, hx_o⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₂ ∩ S11_set w).card)
    have hx_o11 := (Finset.mem_inter.mp hx_o).2
    exact r9_no_two_anchor_sub w hC6 hv1_lt ho₁ ho₂ hne
      (Finset.mem_filter.mp hx_o11).1
      ((w.G'.mem_neighborFinset o₁ x_o).mp (hs1 hx_o11))
      ((w.G'.mem_neighborFinset o₂ x_o).mp (Finset.mem_inter.mp hx_o).1)
      (disj_S10_sub_v1 w hdj10_1) (disj_S10_sub_v1 w hdj10_2) hs1_c hs2_c
  by_contra hne0
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
  have ho_ge := mem_O_set.mp ho
  obtain ⟨s, hs2, hslt, hso_C⟩ := w.houtside_to_S o ho_ge
  have hso_adj : w.G'.Adj s o := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hso_C)
  have hs_S : s ∈ S_set w := mem_S_set.mpr ⟨hs2, hslt⟩
  have hs_in_o : s ∈ w.G'.neighborFinset o := (w.G'.mem_neighborFinset o s).mpr hso_adj.symm
  have hmin_nb := w.hmin_nbhd s o hso_C
  have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset s) (w.G'.neighborFinset o)
  rw [w.G'.card_neighborFinset_eq_degree, w.G'.card_neighborFinset_eq_degree] at hie
  have hs_max := w.hmaxDeg s
  rcases hO_part o ho with ⟨hdj10, hdj01, hsub11, hdeg_o⟩ | ⟨hdj01, hsub10, h11_1, hdeg_o⟩ | ⟨hdj10, hsub01, h11_1, hdeg_o⟩
  · have hs_deg6 : w.G'.degree s = 6 := by omega
    have hinter0 : (w.G'.neighborFinset s ∩ w.G'.neighborFinset o).card = 0 := by omega
    have hinter_disj : Disjoint (w.G'.neighborFinset s) (w.G'.neighborFinset o) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset s ∩ w.G'.neighborFinset o := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp hinter0] at hm; exact Finset.notMem_empty x hm
    have hO_empty : ∀ o' ∈ O_set w, o' = o := fun o' ho' => by
      by_contra hne
      rcases hO_part o' ho' with hS' | h0' | h1'
      · exact hno2_TS ho ho' (Ne.symm hne) ⟨hdj10, hdj01, hsub11, hdeg_o⟩ hS'
      · exact hno_TS_T0 ho ho' (Ne.symm hne) ⟨hdj10, hdj01, hsub11, hdeg_o⟩ h0'
      · exact hno_TS_T1 ho ho' (Ne.symm hne) ⟨hdj10, hdj01, hsub11, hdeg_o⟩ h1'
    have hs11 : s ∈ S11_set w := by
      rcases S_set_mem_partition w hs_S with h11 | h10 | h01
      · exact h11
      · exact absurd hs_in_o (Finset.disjoint_right.mp hdj10 h10)
      · exact absurd hs_in_o (Finset.disjoint_right.mp hdj01 h01)
    have hS11_er : 0 < ((S11_set w).erase s).card := by rw [Finset.card_erase_of_mem hs11]; omega
    obtain ⟨x₂, hx₂_er⟩ := Finset.card_pos.mp hS11_er
    have hx2_ne : x₂ ≠ s := (Finset.mem_erase.mp hx₂_er).1
    have hx2_11 : x₂ ∈ S11_set w := (Finset.mem_erase.mp hx₂_er).2
    have hno_both_sides : ¬ ((w.G'.neighborFinset s ∩ S10_set w).Nonempty ∧
        (w.G'.neighborFinset s ∩ S01_set w).Nonempty) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha10 := (Finset.mem_inter.mp ha).2; have hb01 := (Finset.mem_inter.mp hb).2
      exact c6free_no_S_cross_cycle w hC6 (Finset.mem_filter.mp ha10).1 (Finset.mem_filter.mp hb01).1
        hs_S (Finset.mem_filter.mp hx2_11).1
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hs11) ha10)
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb01))
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hx2_11) ha10)
        (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hs11 (h ▸ hb01))
        hx2_ne.symm
        (Ne.symm fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hx2_11 (h ▸ hb01))
        (Finset.mem_filter.mp ha10).2.1
        ((w.G'.mem_neighborFinset s a).mp (Finset.mem_inter.mp ha).1).symm
        ((w.G'.mem_neighborFinset s b).mp (Finset.mem_inter.mp hb).1)
        (Finset.mem_filter.mp hb01).2.2.symm
        (Finset.mem_filter.mp hx2_11).2.2 (Finset.mem_filter.mp hx2_11).2.1.symm
    have hsub_union_10 : w.G'.neighborFinset s ∩ S10_set w = ∅ →
        w.G'.neighborFinset s ⊆ {v0, v1} ∪ S01_set w ∪ {o} := by
      intro h10_e y hy
      have hsy := (w.G'.mem_neighborFinset s y).mp hy
      by_cases hy2 : y.1 < 2
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        by_cases hy0 : y.1 = 0
        · have : y = v0 := Fin.ext hy0; simp [this]
        · have : y = v1 := Fin.ext (by dsimp [v1]; omega); simp [this]
      · by_cases hyr : y.1 < w.r₀
        · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
          · exact absurd (Finset.disjoint_left.mp hinter_disj hy (hsub11 hy11)) False.elim
          · exfalso; have hm : y ∈ w.G'.neighborFinset s ∩ S10_set w := Finset.mem_inter.mpr ⟨hy, hy10⟩
            rw [h10_e] at hm; exact Finset.notMem_empty y hm
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy01)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (hO_empty y (mem_O_set.mpr (by omega))))
    have hsub_union_01 : w.G'.neighborFinset s ∩ S01_set w = ∅ →
        w.G'.neighborFinset s ⊆ {v0, v1} ∪ S10_set w ∪ {o} := by
      intro h01_e y hy
      have hsy := (w.G'.mem_neighborFinset s y).mp hy
      by_cases hy2 : y.1 < 2
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        by_cases hy0 : y.1 = 0
        · have : y = v0 := Fin.ext hy0; simp [this]
        · have : y = v1 := Fin.ext (by dsimp [v1]; omega); simp [this]
      · by_cases hyr : y.1 < w.r₀
        · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
          · exact absurd (Finset.disjoint_left.mp hinter_disj hy (hsub11 hy11)) False.elim
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy10)
          · exfalso; have hm : y ∈ w.G'.neighborFinset s ∩ S01_set w := Finset.mem_inter.mpr ⟨hy, hy01⟩
            rw [h01_e] at hm; exact Finset.notMem_empty y hm
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (hO_empty y (mem_O_set.mpr (by omega))))
    have hcp : ({v0, v1} : Finset (Fin w.n')).card = 2 :=
      Finset.card_pair (Fin.ne_of_val_ne (by change 0 ≠ 1; omega))
    have hco : ({o} : Finset (Fin w.n')).card = 1 := Finset.card_singleton o
    by_cases h10_e : w.G'.neighborFinset s ∩ S10_set w = ∅
    · have hle := Finset.card_le_card (hsub_union_10 h10_e)
      have h1 := Finset.card_union_le ({v0, v1} ∪ S01_set w) {o}
      have h2 := Finset.card_union_le ({v0, v1} : Finset (Fin w.n')) (S01_set w)
      rw [w.G'.card_neighborFinset_eq_degree] at hle; omega
    · by_cases h01_e : w.G'.neighborFinset s ∩ S01_set w = ∅
      · have hle := Finset.card_le_card (hsub_union_01 h01_e)
        have h1 := Finset.card_union_le ({v0, v1} ∪ S10_set w) {o}
        have h2 := Finset.card_union_le ({v0, v1} : Finset (Fin w.n')) (S10_set w)
        rw [w.G'.card_neighborFinset_eq_degree] at hle; omega
      · exact hno_both_sides ⟨Finset.nonempty_iff_ne_empty.mpr h10_e, Finset.nonempty_iff_ne_empty.mpr h01_e⟩
  · have hs_deg6 : w.G'.degree s = 6 := by omega
    have hinter0 : (w.G'.neighborFinset s ∩ w.G'.neighborFinset o).card = 0 := by omega
    have hinter_disj : Disjoint (w.G'.neighborFinset s) (w.G'.neighborFinset o) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset s ∩ w.G'.neighborFinset o := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp hinter0] at hm; exact Finset.notMem_empty x hm
    obtain ⟨x_o, hx_o⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o ∩ S11_set w).card)
    have hx_o11 := (Finset.mem_inter.mp hx_o).2
    have hO_sub_01 : ∀ o' ∈ O_set w, o' ≠ o → T1 o' := fun o' ho' hne => by
      rcases hO_part o' ho' with hS' | h0' | h1'
      · exact absurd hS' (fun h => hno_TS_T0 ho' ho hne h ⟨hdj01, hsub10, h11_1, hdeg_o⟩)
      · exact absurd h0' (fun h => hno2_T0 ho ho' hne.symm ⟨hdj01, hsub10, h11_1, hdeg_o⟩ h)
      · exact h1'
    have hO1_sub1 : ((O_set w).erase o).card ≤ 1 := by
      by_contra hgt1
      obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((O_set w).erase o).card)
      have hu1O := (Finset.mem_erase.mp hu₁).2; have hu2O := (Finset.mem_erase.mp hu₂).2
      exact hno2_T1 hu1O hu2O hu12
        (hO_sub_01 u₁ hu1O (Finset.mem_erase.mp hu₁).1)
        (hO_sub_01 u₂ hu2O (Finset.mem_erase.mp hu₂).1)
    rcases S_set_mem_partition w hs_S with hs11 | hs10 | hs01
    · obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < (S10_set w).card)
      have hno_01 : ∀ b ∈ S01_set w, ¬ w.G'.Adj s b := fun b hb hsb =>
        c6free_no_anchor1_S_x_o_a w hC6 (Finset.mem_filter.mp hb).1 hs_S (Finset.mem_filter.mp ha₁).1
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (h ▸ hs11) hb)
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) (h ▸ ha₁) hb)
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) hs11 (h ▸ ha₁))
          ho (Finset.mem_filter.mp hb).2.2 hsb.symm hso_adj
          ((w.G'.mem_neighborFinset o a₁).mp (hsub10 ha₁))
          (Finset.mem_filter.mp ha₁).2.1.symm
      have hno_s11 : ∀ x' ∈ (S11_set w).erase s, ¬ w.G'.Adj s x' := fun x' hx' hsx' =>
        c6free_no_anchor1_S_x_o_a w hC6 (Finset.mem_filter.mp (Finset.mem_erase.mp hx').2).1 hs_S
          (Finset.mem_filter.mp ha₁).1 (Finset.mem_erase.mp hx').1
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (Finset.mem_erase.mp hx').2 (h ▸ ha₁))
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) hs11 (h ▸ ha₁))
          ho (Finset.mem_filter.mp (Finset.mem_erase.mp hx').2).2.2 hsx'.symm hso_adj
          ((w.G'.mem_neighborFinset o a₁).mp (hsub10 ha₁))
          (Finset.mem_filter.mp ha₁).2.1.symm
      have hsub_Ns : w.G'.neighborFinset s ⊆ ({v0, v1} : Finset (Fin w.n')) ∪ O_set w := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        have hne_sy : y ≠ s := (w.G'.ne_of_adj hsy).symm
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ ?_
          by_cases hy0 : y.1 = 0
          · have : y = v0 := Fin.ext hy0; simp [this]
          · have : y = v1 := Fin.ext (by dsimp [v1]; omega); simp [this]
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · exact absurd hsy (hno_s11 y (Finset.mem_erase.mpr ⟨hne_sy, hy11⟩))
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (hsub10 hy10)) False.elim
            · exact absurd hsy (hno_01 y hy01)
          · exact Finset.mem_union_right _ (mem_O_set.mpr (by omega))
      have hcard_le := Finset.card_le_card hsub_Ns
      have h1 := Finset.card_union_le ({v0, v1} : Finset (Fin w.n')) (O_set w)
      have hcp : ({v0, v1} : Finset (Fin w.n')).card = 2 :=
        Finset.card_pair (Fin.ne_of_val_ne (by change 0 ≠ 1; omega))
      have herO := Finset.card_erase_of_mem ho
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le; omega
    · have hno_01 : ∀ b ∈ S01_set w, ¬ w.G'.Adj s b := fun b hb hsb => by
        have her10 : 0 < ((S10_set w).erase s).card := by rw [Finset.card_erase_of_mem hs10]; omega
        obtain ⟨a₂, ha₂_er⟩ := Finset.card_pos.mp her10
        exact c6free_no_S10_o_S10_S01_cycle w hC6
          (Finset.mem_filter.mp (Finset.mem_erase.mp ha₂_er).2).1 hs_S (Finset.mem_filter.mp hb).1
          (Finset.mem_erase.mp ha₂_er).1
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) (Finset.mem_erase.mp ha₂_er).2 (h ▸ hb))
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hs10 (h ▸ hb))
          ho (Finset.mem_filter.mp (Finset.mem_erase.mp ha₂_er).2).2.1
          ((w.G'.mem_neighborFinset o a₂).mp (hsub10 (Finset.mem_erase.mp ha₂_er).2)).symm
          hso_adj.symm hsb (Finset.mem_filter.mp hb).2.2.symm
      have hsub_Ns : w.G'.neighborFinset s ⊆
          {v0} ∪ ((S11_set w).erase x_o) ∪ {o} := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          by_cases hy0 : y.1 = 0
          · exact Finset.mem_singleton.mpr (Fin.ext hy0)
          · have hy1 : y = v1 := Fin.ext (by dsimp [v1]; omega)
            rw [hy1] at hsy; exact absurd hsy.symm (Finset.mem_filter.mp hs10).2.2
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · have hy_ne_xo : y ≠ x_o := fun h =>
                Finset.disjoint_left.mp hinter_disj hy (h ▸ (Finset.mem_inter.mp hx_o).1)
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy_ne_xo, hy11⟩))
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (hsub10 hy10)) False.elim
            · exact absurd hsy (hno_01 y hy01)
          · by_cases hyo : y = o
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hyo)
            · exact absurd hs10 (Finset.disjoint_left.mp (hO_sub_01 y (mem_O_set.mpr (by omega)) hyo).1
                ((w.G'.mem_neighborFinset y s).mpr hsy.symm))
      have h1 := Finset.card_union_le ({v0} ∪ (S11_set w).erase x_o) {o}
      have h2 := Finset.card_union_le ({v0} : Finset (Fin w.n')) ((S11_set w).erase x_o)
      have hcv0 : ({v0} : Finset (Fin w.n')).card = 1 := Finset.card_singleton v0
      have hco : ({o} : Finset (Fin w.n')).card = 1 := Finset.card_singleton o
      have her := Finset.card_erase_of_mem hx_o11
      have hcard_le := Finset.card_le_card hsub_Ns
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le; omega
    · exact absurd hs_in_o (Finset.disjoint_right.mp hdj01 hs01)
  · have hs_deg6 : w.G'.degree s = 6 := by omega
    have hinter0 : (w.G'.neighborFinset s ∩ w.G'.neighborFinset o).card = 0 := by omega
    have hinter_disj : Disjoint (w.G'.neighborFinset s) (w.G'.neighborFinset o) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset s ∩ w.G'.neighborFinset o := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp hinter0] at hm; exact Finset.notMem_empty x hm
    obtain ⟨x_o, hx_o⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o ∩ S11_set w).card)
    have hx_o11 := (Finset.mem_inter.mp hx_o).2
    have hO_sub_10 : ∀ o' ∈ O_set w, o' ≠ o → T0 o' := fun o' ho' hne => by
      rcases hO_part o' ho' with hS' | h0' | h1'
      · exact absurd hS' (fun h => hno_TS_T1 ho' ho hne h ⟨hdj10, hsub01, h11_1, hdeg_o⟩)
      · exact h0'
      · exact absurd h1' (fun h => hno2_T1 ho ho' hne.symm ⟨hdj10, hsub01, h11_1, hdeg_o⟩ h)
    have hO0_sub1 : ((O_set w).erase o).card ≤ 1 := by
      by_contra hgt1
      obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((O_set w).erase o).card)
      have hu1O := (Finset.mem_erase.mp hu₁).2; have hu2O := (Finset.mem_erase.mp hu₂).2
      exact hno2_T0 hu1O hu2O hu12
        (hO_sub_10 u₁ hu1O (Finset.mem_erase.mp hu₁).1)
        (hO_sub_10 u₂ hu2O (Finset.mem_erase.mp hu₂).1)
    rcases S_set_mem_partition w hs_S with hs11 | hs10 | hs01
    · obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (S01_set w).card)
      have hno_10 : ∀ a ∈ S10_set w, ¬ w.G'.Adj s a := fun a ha hsa =>
        c6free_no_anchor0_S_x_o_b w hC6 (Finset.mem_filter.mp ha).1 hs_S (Finset.mem_filter.mp hb₁).1
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hs11) ha)
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha (h ▸ hb₁))
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hs11 (h ▸ hb₁))
          ho (Finset.mem_filter.mp ha).2.1 hsa.symm hso_adj
          ((w.G'.mem_neighborFinset o b₁).mp (hsub01 hb₁))
          (Finset.mem_filter.mp hb₁).2.2.symm
      have hno_s11 : ∀ x' ∈ (S11_set w).erase s, ¬ w.G'.Adj s x' := fun x' hx' hsx' =>
        c6free_no_anchor0_S_x_o_b w hC6 (Finset.mem_filter.mp (Finset.mem_erase.mp hx').2).1 hs_S
          (Finset.mem_filter.mp hb₁).1 (Finset.mem_erase.mp hx').1
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) (Finset.mem_erase.mp hx').2 (h ▸ hb₁))
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hs11 (h ▸ hb₁))
          ho (Finset.mem_filter.mp (Finset.mem_erase.mp hx').2).2.1 hsx'.symm hso_adj
          ((w.G'.mem_neighborFinset o b₁).mp (hsub01 hb₁))
          (Finset.mem_filter.mp hb₁).2.2.symm
      have hsub_Ns : w.G'.neighborFinset s ⊆ ({v0, v1} : Finset (Fin w.n')) ∪ O_set w := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        have hne_sy : y ≠ s := (w.G'.ne_of_adj hsy).symm
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ ?_
          by_cases hy0 : y.1 = 0
          · have : y = v0 := Fin.ext hy0; simp [this]
          · have : y = v1 := Fin.ext (by dsimp [v1]; omega); simp [this]
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · exact absurd hsy (hno_s11 y (Finset.mem_erase.mpr ⟨hne_sy, hy11⟩))
            · exact absurd hsy (hno_10 y hy10)
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (hsub01 hy01)) False.elim
          · exact Finset.mem_union_right _ (mem_O_set.mpr (by omega))
      have hcard_le := Finset.card_le_card hsub_Ns
      have h1 := Finset.card_union_le ({v0, v1} : Finset (Fin w.n')) (O_set w)
      have hcp : ({v0, v1} : Finset (Fin w.n')).card = 2 :=
        Finset.card_pair (Fin.ne_of_val_ne (by change 0 ≠ 1; omega))
      have herO := Finset.card_erase_of_mem ho
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le; omega
    · exact absurd hs_in_o (Finset.disjoint_right.mp hdj10 hs10)
    · have hno_10 : ∀ a ∈ S10_set w, ¬ w.G'.Adj s a := fun a ha hsa => by
        have her01 : 0 < ((S01_set w).erase s).card := by rw [Finset.card_erase_of_mem hs01]; omega
        obtain ⟨b₂, hb₂_er⟩ := Finset.card_pos.mp her01
        exact c6free_no_S01_o_S01_S10_cycle w hC6
          (Finset.mem_filter.mp ha).1 hs_S (Finset.mem_filter.mp (Finset.mem_erase.mp hb₂_er).2).1
          (Ne.symm fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) (h ▸ ha) hs01)
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha (h ▸ (Finset.mem_erase.mp hb₂_er).2))
          (Finset.mem_erase.mp hb₂_er).1.symm ho
          (Finset.mem_filter.mp (Finset.mem_erase.mp hb₂_er).2).2.2
          ((w.G'.mem_neighborFinset o b₂).mp (hsub01 (Finset.mem_erase.mp hb₂_er).2)).symm
          hso_adj.symm hsa (Finset.mem_filter.mp ha).2.1.symm
      have hsub_Ns : w.G'.neighborFinset s ⊆
          {v1} ∪ ((S11_set w).erase x_o) ∪ {o} := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          by_cases hy1 : y.1 = 1
          · exact Finset.mem_singleton.mpr (Fin.ext hy1)
          · have hy0 : y = v0 := Fin.ext (by dsimp [v0]; omega)
            rw [hy0] at hsy; exact absurd hsy.symm (Finset.mem_filter.mp hs01).2.1
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · have hy_ne_xo : y ≠ x_o := fun h =>
                Finset.disjoint_left.mp hinter_disj hy (h ▸ (Finset.mem_inter.mp hx_o).1)
              exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy_ne_xo, hy11⟩))
            · exact absurd hsy (hno_10 y hy10)
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (hsub01 hy01)) False.elim
          · by_cases hyo : y = o
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hyo)
            · exact absurd hs01 (Finset.disjoint_left.mp (hO_sub_10 y (mem_O_set.mpr (by omega)) hyo).1
                ((w.G'.mem_neighborFinset y s).mpr hsy.symm))
      have h1 := Finset.card_union_le ({v1} ∪ (S11_set w).erase x_o) {o}
      have h2 := Finset.card_union_le ({v1} : Finset (Fin w.n')) ((S11_set w).erase x_o)
      have hcv1 : ({v1} : Finset (Fin w.n')).card = 1 := Finset.card_singleton v1
      have hco : ({o} : Finset (Fin w.n')).card = 1 := Finset.card_singleton o
      have her := Finset.card_erase_of_mem hx_o11
      have hcard_le := Finset.card_le_card hsub_Ns
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le; omega

theorem e2_r9_133 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (h11 : w.k11 = 1) (h10 : w.k10 = 3) (h01 : w.k01 = 3) :
    (O_set w.toReducedWitness).card ≤ 2 :=
  e2_r9_133_rw w.toReducedWitness hC6 hr9
    (by rw [S11_card_pw w, h11]) (by rw [S10_card_pw w, h10]) (by rw [S01_card_pw w, h01])

theorem e2_r9_232 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (h11 : w.k11 = 2) (h10 : w.k10 = 3) (h01 : w.k01 = 2) :
    (O_set w.toReducedWitness).card ≤ 1 :=
  e2_r9_232_rw w.toReducedWitness hC6 hr9
    (by rw [S11_card_pw w, h11]) (by rw [S10_card_pw w, h10]) (by rw [S01_card_pw w, h01])

theorem e2_r9_322 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr9 : w.r₀ = 9) (h11 : w.k11 = 3) (h10 : w.k10 = 2) (h01 : w.k01 = 2) :
    (O_set w.toReducedWitness).card = 0 :=
  e2_r9_322_rw w.toReducedWitness hC6 hr9
    (by rw [S11_card_pw w, h11]) (by rw [S10_card_pw w, h10]) (by rw [S01_card_pw w, h01])

end

end D6