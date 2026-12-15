module

public import D6.E2Helpers_D6

/-!
# D6.E2Bounds_r10_12

Post-`(e1)` `(e2)` outside-size caps for `r₀ ∈ {10, 11, 12}` (`Δ = 6, T = 21`):
* `r₀ = 12 → (O_set w.toReducedWitness).card ≤ 1`
* `r₀ = 11 → (O_set w.toReducedWitness).card ≤ 2`
* `r₀ = 10 → (O_set w.toReducedWitness).card ≤ 2` and `(2 ≤ w.k11 → (O_set w.toReducedWitness).card = 0)`
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

private lemma deg_S_ge_of_rge10 {T : ℕ} (w : ReducedWitness 6 T) (hC6 : C6Free w.G')
    (hr₀ : 10 ≤ w.r₀) {o : Fin w.n'} (ho : o ∈ O_set w) :
    w.r₀ - 6 ≤ (w.G'.neighborFinset o ∩ S_set w).card := by
  have hno_O : (w.G'.neighborFinset o ∩ O_set w).card = 0 := by
    by_contra hne0
    obtain ⟨o', ho'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
    have ho'O := (Finset.mem_inter.mp ho').2
    have hoo' := (w.G'.mem_neighborFinset o o').mp (Finset.mem_inter.mp ho').1
    exact c6free_no_O_edge_rge10 w hC6 hr₀ ho ho'O hoo'
  have hmin := reduced_min_degree w o
  have hsp := deg_O_split w ho
  omega

private lemma erase_c_split_anchors {Δ T : ℕ} (w : ReducedWitness Δ T)
    (o c : Fin w.n') :
    (w.G'.neighborFinset o ∩ S_set w).erase c ⊆
      (((w.G'.neighborFinset o ∩ w.G'.neighborFinset ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) ∩
        S_set w).erase c) ∪
      (((w.G'.neighborFinset o ∩ w.G'.neighborFinset ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) ∩
        S_set w).erase c) := by
  intro x hx
  have hne := (Finset.mem_erase.mp hx).1
  have hxN := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
  have hxS := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
  have hb := mem_S_set.mp hxS
  rcases w.hR₀_in x hb.1 hb.2 with h0 | h1
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨hxN, (w.G'.mem_neighborFinset ⟨0, _⟩ x).mpr h0⟩, hxS⟩⟩)
  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨hxN, (w.G'.mem_neighborFinset ⟨1, _⟩ x).mpr h1⟩, hxS⟩⟩)

private lemma nbr_S_split_card {Δ T : ℕ} (w : ReducedWitness Δ T) (o : Fin w.n') :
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

private lemma e2_O_le_one_r12_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr12 : w.r₀ = 12) :
    (O_set w).card ≤ 1 := by
  have hpart := S_partition_card w
  have h10 := S11_add_S10_le w
  have h01 := S11_add_S01_le w
  have hS11_0 : (S11_set w).card = 0 := by omega
  have hS10_5 : (S10_set w).card = 5 := by omega
  have hS01_5 : (S01_set w).card = 5 := by omega
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  by_contra hgt1
  obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (O_set w).card)
  have hd1 := deg_S_ge_of_rge10 w hC6 (by omega) ho₁
  have hd2 := deg_S_ge_of_rge10 w hC6 (by omega) ho₂
  have hS_10 : (S_set w).card = 10 := by rw [S_set_card]; omega
  have hinter_nonempty : ((w.G'.neighborFinset o₁ ∩ S_set w) ∩ (w.G'.neighborFinset o₂ ∩ S_set w)).Nonempty := by
    have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
      (w.G'.neighborFinset o₁ ∩ S_set w) ∪ (w.G'.neighborFinset o₂ ∩ S_set w) ⊆ S_set w)
    have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S_set w)
      (w.G'.neighborFinset o₂ ∩ S_set w)
    exact Finset.card_pos.mp (by omega)
  obtain ⟨c, hc⟩ := hinter_nonempty
  have hc1 := (Finset.mem_inter.mp hc).1
  have hc2 := (Finset.mem_inter.mp hc).2
  have hcS := (Finset.mem_inter.mp hc1).2
  have ho1c := (w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1
  have ho2c := (w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1
  let A₁ := ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c
  let A₂ := ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c
  let B₁ := ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c
  let B₂ := ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c
  have hsum1 : 5 ≤ A₁.card + B₁.card := by
    have her := Finset.card_erase_add_one hc1
    have hle := Finset.card_le_card (erase_c_split_anchors w o₁ c)
    have hle_u := Finset.card_union_le A₁ B₁
    dsimp [A₁, B₁, v0, v1] at hle_u ⊢; omega
  have hsum2 : 5 ≤ A₂.card + B₂.card := by
    have her := Finset.card_erase_add_one hc2
    have hle := Finset.card_le_card (erase_c_split_anchors w o₂ c)
    have hle_u := Finset.card_union_le A₂ B₂
    dsimp [A₂, B₂, v0, v1] at hle_u ⊢; omega
  have hA_sub_10 : ∀ {o : Fin w.n'},
      ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c ⊆ (S10_set w).erase c := by
    intro o x hx
    have hne := (Finset.mem_erase.mp hx).1
    have hxS := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
    have hx0 : w.G'.Adj v0 x := (w.G'.mem_neighborFinset v0 x).mp
      (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1).2
    rcases S_set_mem_partition w hxS with h11 | h10 | h01
    · exfalso; have hle := Finset.card_pos.mpr ⟨x, h11⟩; omega
    · exact Finset.mem_erase.mpr ⟨hne, h10⟩
    · exfalso; exact (Finset.mem_filter.mp h01).2.1 hx0
  have hB_sub_01 : ∀ {o : Fin w.n'},
      ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c ⊆ (S01_set w).erase c := by
    intro o x hx
    have hne := (Finset.mem_erase.mp hx).1
    have hxS := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
    have hx1 : w.G'.Adj v1 x := (w.G'.mem_neighborFinset v1 x).mp
      (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1).2
    rcases S_set_mem_partition w hxS with h11 | h10 | h01
    · exfalso; have hle := Finset.card_pos.mpr ⟨x, h11⟩; omega
    · exfalso; exact (Finset.mem_filter.mp h10).2.2 hx1
    · exact Finset.mem_erase.mpr ⟨hne, h01⟩
  have hA1_le : A₁.card ≤ ((S10_set w).erase c).card := Finset.card_le_card (hA_sub_10 (o := o₁))
  have hA2_le : A₂.card ≤ ((S10_set w).erase c).card := Finset.card_le_card (hA_sub_10 (o := o₂))
  have hB1_le : B₁.card ≤ ((S01_set w).erase c).card := Finset.card_le_card (hB_sub_01 (o := o₁))
  have hB2_le : B₂.card ≤ ((S01_set w).erase c).card := Finset.card_le_card (hB_sub_01 (o := o₂))
  have hdA := c6free_common_S_nbr_anchor_dichotomy w hC6 hv0_lt ho₁ ho₂ ho12 hcS ho1c ho2c
  have hdB := c6free_common_S_nbr_anchor_dichotomy w hC6 hv1_lt ho₁ ho₂ ho12 hcS ho1c ho2c
  dsimp only [A₁, A₂] at hdA hA1_le hA2_le hsum1 hsum2
  dsimp only [B₁, B₂] at hdB hB1_le hB2_le hsum1 hsum2
  rcases S_set_mem_partition w hcS with hc11 | hc10 | hc01
  · have := Finset.card_pos.mpr ⟨c, hc11⟩; omega
  · have her10 : ((S10_set w).erase c).card = 4 := by
      have := Finset.card_erase_add_one hc10; omega
    have hB01_le5 : ((S01_set w).erase c).card ≤ 5 :=
      le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (by omega)
    rcases hdA with hA1 | hA2 | ⟨u, hu1, hu2⟩ <;>
    rcases hdB with hB1 | hB2 | ⟨v, hv1, hv2⟩
    · change _ = ∅ at hA1; change _ = ∅ at hB1; rw [hA1, Finset.card_empty] at hsum1; rw [hB1, Finset.card_empty] at hsum1; omega
    · change _ = ∅ at hA1; change _ = ∅ at hB2; rw [hA1, Finset.card_empty] at hsum1; rw [hB2, Finset.card_empty] at hsum2; omega
    · change _ = ∅ at hA1; change _ = {v} at hv1; rw [hA1, Finset.card_empty] at hsum1; rw [hv1, Finset.card_singleton] at hsum1; omega
    · change _ = ∅ at hA2; change _ = ∅ at hB1; rw [hA2, Finset.card_empty] at hsum2; rw [hB1, Finset.card_empty] at hsum1; omega
    · change _ = ∅ at hA2; change _ = ∅ at hB2; rw [hA2, Finset.card_empty] at hsum2; rw [hB2, Finset.card_empty] at hsum2; omega
    · change _ = ∅ at hA2; change _ = {v} at hv2; rw [hA2, Finset.card_empty] at hsum2; rw [hv2, Finset.card_singleton] at hsum2; omega
    · change _ = {u} at hu1; change _ = ∅ at hB1; rw [hu1, Finset.card_singleton] at hsum1; rw [hB1, Finset.card_empty] at hsum1; omega
    · change _ = {u} at hu2; change _ = ∅ at hB2; rw [hu2, Finset.card_singleton] at hsum2; rw [hB2, Finset.card_empty] at hsum2; omega
    · change _ = {u} at hu1; change _ = {v} at hv1; rw [hu1, Finset.card_singleton] at hsum1; rw [hv1, Finset.card_singleton] at hsum1; omega
  · have her01 : ((S01_set w).erase c).card = 4 := by
      have := Finset.card_erase_add_one hc01; omega
    have hA10_le5 : ((S10_set w).erase c).card ≤ 5 :=
      le_trans (Finset.card_le_card (Finset.erase_subset _ _)) (by omega)
    rcases hdA with hA1 | hA2 | ⟨u, hu1, hu2⟩ <;>
    rcases hdB with hB1 | hB2 | ⟨v, hv1, hv2⟩
    · change _ = ∅ at hA1; change _ = ∅ at hB1; rw [hA1, Finset.card_empty] at hsum1; rw [hB1, Finset.card_empty] at hsum1; omega
    · change _ = ∅ at hA1; change _ = ∅ at hB2; rw [hA1, Finset.card_empty] at hsum1; rw [hB2, Finset.card_empty] at hsum2; omega
    · change _ = ∅ at hA1; change _ = {v} at hv1; rw [hA1, Finset.card_empty] at hsum1; rw [hv1, Finset.card_singleton] at hsum1; omega
    · change _ = ∅ at hA2; change _ = ∅ at hB1; rw [hA2, Finset.card_empty] at hsum2; rw [hB1, Finset.card_empty] at hsum1; omega
    · change _ = ∅ at hA2; change _ = ∅ at hB2; rw [hA2, Finset.card_empty] at hsum2; rw [hB2, Finset.card_empty] at hsum2; omega
    · change _ = ∅ at hA2; change _ = {v} at hv2; rw [hA2, Finset.card_empty] at hsum2; rw [hv2, Finset.card_singleton] at hsum2; omega
    · change _ = {u} at hu1; change _ = ∅ at hB1; rw [hu1, Finset.card_singleton] at hsum1; rw [hB1, Finset.card_empty] at hsum1; omega
    · change _ = {u} at hu2; change _ = ∅ at hB2; rw [hu2, Finset.card_singleton] at hsum2; rw [hB2, Finset.card_empty] at hsum2; omega
    · change _ = {u} at hu1; change _ = {v} at hv1; rw [hu1, Finset.card_singleton] at hsum1; rw [hv1, Finset.card_singleton] at hsum1; omega

private lemma e2_O_le_two_r11_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr11 : w.r₀ = 11) :
    (O_set w).card ≤ 2 := by
  have h10 := S11_add_S10_le w
  have h01 := S11_add_S01_le w
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  let P : Fin w.n' → Prop := fun o => 4 ≤ (w.G'.neighborFinset o ∩ S01_set w).card
  let Q : Fin w.n' → Prop := fun o => 4 ≤ (w.G'.neighborFinset o ∩ S10_set w).card
  have hPQ_not : ∀ {o : Fin w.n'}, o ∈ O_set w → ¬ (P o ∧ Q o) := by
    intro o _ ⟨hP, hQ⟩
    have hdisj : Disjoint (w.G'.neighborFinset o ∩ S01_set w) (w.G'.neighborFinset o ∩ S10_set w) :=
      (S10_disjoint_S01 w).symm.mono Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left :
      (w.G'.neighborFinset o ∩ S01_set w) ∪ (w.G'.neighborFinset o ∩ S10_set w) ⊆ w.G'.neighborFinset o)
    rw [Finset.card_union_of_disjoint hdisj, w.G'.card_neighborFinset_eq_degree] at hle
    have hdeg := w.hmaxDeg o
    dsimp only [P, Q] at hP hQ
    omega
  have hP_at_most_one : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
      P o₁ → P o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne hP1 hP2
    have hinter : ((w.G'.neighborFinset o₁ ∩ S01_set w) ∩ (w.G'.neighborFinset o₂ ∩ S01_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (w.G'.neighborFinset o₁ ∩ S01_set w) ∪ (w.G'.neighborFinset o₂ ∩ S01_set w) ⊆ S01_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S01_set w)
        (w.G'.neighborFinset o₂ ∩ S01_set w)
      dsimp only [P] at hP1 hP2
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter
    have hc1 := (Finset.mem_inter.mp hc).1
    have hc2 := (Finset.mem_inter.mp hc).2
    have hcS : c ∈ S_set w := (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
    have hsub : ∀ {o : Fin w.n'}, (w.G'.neighborFinset o ∩ S01_set w).erase c ⊆
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c := by
      intro o x hx
      have hxm := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hxm.1, (w.G'.mem_neighborFinset v1 x).mpr (Finset.mem_filter.mp hxm.2).2.2⟩,
         (Finset.mem_filter.mp hxm.2).1⟩⟩
    have her1 := Finset.card_erase_add_one hc1
    have her2 := Finset.card_erase_add_one hc2
    have hle1 := Finset.card_le_card (hsub (o := o₁))
    have hle2 := Finset.card_le_card (hsub (o := o₂))
    dsimp only [P] at hP1 hP2
    exact c6free_shared_S_anchor_card_lt w hC6 hv1_lt ho₁ ho₂ hne hcS
      ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
      ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
      (by omega) (by omega)
  have hQ_at_most_one : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
      Q o₁ → Q o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne hQ1 hQ2
    have hinter : ((w.G'.neighborFinset o₁ ∩ S10_set w) ∩ (w.G'.neighborFinset o₂ ∩ S10_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (w.G'.neighborFinset o₁ ∩ S10_set w) ∪ (w.G'.neighborFinset o₂ ∩ S10_set w) ⊆ S10_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S10_set w)
        (w.G'.neighborFinset o₂ ∩ S10_set w)
      dsimp only [Q] at hQ1 hQ2
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter
    have hc1 := (Finset.mem_inter.mp hc).1
    have hc2 := (Finset.mem_inter.mp hc).2
    have hcS : c ∈ S_set w := (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
    have hsub : ∀ {o : Fin w.n'}, (w.G'.neighborFinset o ∩ S10_set w).erase c ⊆
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c := by
      intro o x hx
      have hxm := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hxm.1, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hxm.2).2.1⟩,
         (Finset.mem_filter.mp hxm.2).1⟩⟩
    have her1 := Finset.card_erase_add_one hc1
    have her2 := Finset.card_erase_add_one hc2
    have hle1 := Finset.card_le_card (hsub (o := o₁))
    have hle2 := Finset.card_le_card (hsub (o := o₂))
    dsimp only [Q] at hQ1 hQ2
    exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt ho₁ ho₂ hne hcS
      ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
      ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
      (by omega) (by omega)
  have hpair : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
      (P o₁ ∧ Q o₂) ∨ (Q o₁ ∧ P o₂) := by
    intro o₁ o₂ ho₁ ho₂ hne
    have hd1 := deg_S_ge_of_rge10 w hC6 (by omega) ho₁
    have hd2 := deg_S_ge_of_rge10 w hC6 (by omega) ho₂
    have hS_9 : (S_set w).card = 9 := by rw [S_set_card]; omega
    have hinter : ((w.G'.neighborFinset o₁ ∩ S_set w) ∩ (w.G'.neighborFinset o₂ ∩ S_set w)).Nonempty := by
      have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
        (w.G'.neighborFinset o₁ ∩ S_set w) ∪ (w.G'.neighborFinset o₂ ∩ S_set w) ⊆ S_set w)
      have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S_set w)
        (w.G'.neighborFinset o₂ ∩ S_set w)
      exact Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := hinter
    have hc1 := (Finset.mem_inter.mp hc).1
    have hc2 := (Finset.mem_inter.mp hc).2
    have hcS := (Finset.mem_inter.mp hc1).2
    have ho1c := (w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1
    have ho2c := (w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1
    let A₁ := ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c
    let A₂ := ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c
    let B₁ := ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c
    let B₂ := ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c
    have hsum1 : 4 ≤ A₁.card + B₁.card := by
      have her := Finset.card_erase_add_one hc1
      have hle := Finset.card_le_card (erase_c_split_anchors w o₁ c)
      have hle_u := Finset.card_union_le A₁ B₁
      dsimp [A₁, B₁, v0, v1] at hle_u ⊢; omega
    have hsum2 : 4 ≤ A₂.card + B₂.card := by
      have her := Finset.card_erase_add_one hc2
      have hle := Finset.card_le_card (erase_c_split_anchors w o₂ c)
      have hle_u := Finset.card_union_le A₂ B₂
      dsimp [A₂, B₂, v0, v1] at hle_u ⊢; omega
    have empty_A_implies_P : ∀ {o : Fin w.n'},
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c = ∅ →
        4 ≤ ((w.G'.neighborFinset o ∩ S_set w).erase c).card →
        P o := by
      intro o hA0 hcard4
      have hsub : (w.G'.neighborFinset o ∩ S_set w).erase c ⊆ w.G'.neighborFinset o ∩ S01_set w := by
        intro x hx
        have hne := (Finset.mem_erase.mp hx).1
        have hxN := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
        have hxS := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
        have hx_not0 : ¬ w.G'.Adj v0 x := by
          intro hadj0
          have hm : x ∈ ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hxN, (w.G'.mem_neighborFinset v0 x).mpr hadj0⟩, hxS⟩⟩
          rw [hA0] at hm; exact Finset.notMem_empty x hm
        rcases S_set_mem_partition w hxS with h11 | h10 | h01
        · exact absurd (Finset.mem_filter.mp h11).2.1 hx_not0
        · exact absurd (Finset.mem_filter.mp h10).2.1 hx_not0
        · exact Finset.mem_inter.mpr ⟨hxN, h01⟩
      exact le_trans hcard4 (Finset.card_le_card hsub)
    have empty_B_implies_Q : ∀ {o : Fin w.n'},
        ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c = ∅ →
        4 ≤ ((w.G'.neighborFinset o ∩ S_set w).erase c).card →
        Q o := by
      intro o hB0 hcard4
      have hsub : (w.G'.neighborFinset o ∩ S_set w).erase c ⊆ w.G'.neighborFinset o ∩ S10_set w := by
        intro x hx
        have hne := (Finset.mem_erase.mp hx).1
        have hxN := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).1
        have hxS := (Finset.mem_inter.mp (Finset.mem_erase.mp hx).2).2
        have hx_not1 : ¬ w.G'.Adj v1 x := by
          intro hadj1
          have hm : x ∈ ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c :=
            Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr
              ⟨Finset.mem_inter.mpr ⟨hxN, (w.G'.mem_neighborFinset v1 x).mpr hadj1⟩, hxS⟩⟩
          rw [hB0] at hm; exact Finset.notMem_empty x hm
        rcases S_set_mem_partition w hxS with h11 | h10 | h01
        · exact absurd (Finset.mem_filter.mp h11).2.2 hx_not1
        · exact Finset.mem_inter.mpr ⟨hxN, h10⟩
        · exact absurd (Finset.mem_filter.mp h01).2.2 hx_not1
      exact le_trans hcard4 (Finset.card_le_card hsub)
    have her1 := Finset.card_erase_add_one hc1
    have her2 := Finset.card_erase_add_one hc2
    have hdA := c6free_common_S_nbr_anchor_dichotomy w hC6 hv0_lt ho₁ ho₂ hne hcS ho1c ho2c
    have hdB := c6free_common_S_nbr_anchor_dichotomy w hC6 hv1_lt ho₁ ho₂ hne hcS ho1c ho2c
    dsimp only [A₁, A₂] at hdA hsum1 hsum2; dsimp only [B₁, B₂] at hdB hsum1 hsum2
    rcases hdA with hA1 | hA2 | ⟨u, hu1, hu2⟩ <;>
    rcases hdB with hB1 | hB2 | ⟨v, hv1, hv2⟩
    · change _ = ∅ at hA1; change _ = ∅ at hB1; rw [hA1, Finset.card_empty] at hsum1; rw [hB1, Finset.card_empty] at hsum1; omega
    · exact Or.inl ⟨empty_A_implies_P hA1 (by omega), empty_B_implies_Q hB2 (by omega)⟩
    · change _ = ∅ at hA1; change _ = {v} at hv1; rw [hA1, Finset.card_empty] at hsum1; rw [hv1, Finset.card_singleton] at hsum1; omega
    · exact Or.inr ⟨empty_B_implies_Q hB1 (by omega), empty_A_implies_P hA2 (by omega)⟩
    · change _ = ∅ at hA2; change _ = ∅ at hB2; rw [hA2, Finset.card_empty] at hsum2; rw [hB2, Finset.card_empty] at hsum2; omega
    · change _ = ∅ at hA2; change _ = {v} at hv2; rw [hA2, Finset.card_empty] at hsum2; rw [hv2, Finset.card_singleton] at hsum2; omega
    · change _ = {u} at hu1; change _ = ∅ at hB1; rw [hu1, Finset.card_singleton] at hsum1; rw [hB1, Finset.card_empty] at hsum1; omega
    · change _ = {u} at hu2; change _ = ∅ at hB2; rw [hu2, Finset.card_singleton] at hsum2; rw [hB2, Finset.card_empty] at hsum2; omega
    · change _ = {u} at hu1; change _ = {v} at hv1; rw [hu1, Finset.card_singleton] at hsum1; rw [hv1, Finset.card_singleton] at hsum1; omega
  by_contra hgt2
  obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (O_set w).card)
  have hrem_pos : 0 < (((O_set w).erase o₁).erase o₂).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, ho₂⟩),
        Finset.card_erase_of_mem ho₁]
    omega
  obtain ⟨o₃, ho3_er⟩ := Finset.card_pos.mp hrem_pos
  have ho32 : o₃ ≠ o₂ := (Finset.mem_erase.mp ho3_er).1
  have ho31 : o₃ ≠ o₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).1
  have ho₃ : o₃ ∈ O_set w := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).2
  rcases hpair ho₁ ho₂ ho12 with ⟨hP1, hQ2⟩ | ⟨hQ1, hP2⟩
  · rcases hpair ho₁ ho₃ ho31.symm with ⟨_, hQ3⟩ | ⟨hQ1, _⟩
    · exact hQ_at_most_one ho₂ ho₃ ho32.symm hQ2 hQ3
    · exact hPQ_not ho₁ ⟨hP1, hQ1⟩
  · rcases hpair ho₁ ho₃ ho31.symm with ⟨hP1, _⟩ | ⟨_, hP3⟩
    · exact hPQ_not ho₁ ⟨hP1, hQ1⟩
    · exact hP_at_most_one ho₂ ho₃ ho32.symm hP2 hP3

private lemma e2_O_empty_r10_k11_ge2_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr10 : w.r₀ = 10) (hk11 : 2 ≤ (S11_set w).card) :
    (O_set w).card = 0 := by
  have hpart := S_partition_card w
  have h10 := S11_add_S10_le w
  have h01 := S11_add_S01_le w
  have hS11_2 : (S11_set w).card = 2 := by omega
  have hS10_3 : (S10_set w).card = 3 := by omega
  have hS01_3 : (S01_set w).card = 3 := by omega
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (S11_set w).card)
  have hO_classify : ∀ o ∈ O_set w,
      (w.G'.degree o = 4 ∧ S10_set w ⊆ w.G'.neighborFinset o ∧ Disjoint (w.G'.neighborFinset o) (S01_set w)) ∨
      (w.G'.degree o = 4 ∧ S01_set w ⊆ w.G'.neighborFinset o ∧ Disjoint (w.G'.neighborFinset o) (S10_set w)) := by
    intro o ho
    have hno_O : (w.G'.neighborFinset o ∩ O_set w).card = 0 := by
      by_contra hne0
      obtain ⟨o', ho'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
      exact c6free_no_O_edge_rge10 w hC6 (by omega) ho (Finset.mem_inter.mp ho').2
        ((w.G'.mem_neighborFinset o o').mp (Finset.mem_inter.mp ho').1)
    have hd_S := deg_S_ge_of_rge10 w hC6 (by omega) ho
    have hno_both : ¬ ((w.G'.neighborFinset o ∩ S10_set w).Nonempty ∧
        (w.G'.neighborFinset o ∩ S01_set w).Nonempty) := by
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      have ha10 := (Finset.mem_inter.mp ha).2
      have hb01 := (Finset.mem_inter.mp hb).2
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
      have hy1_11 := (Finset.mem_inter.mp hy₁).2
      have hy2_11 := (Finset.mem_inter.mp hy₂).2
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
      have hy1_11 := (Finset.mem_inter.mp hy₁).2
      have hy2_11 := (Finset.mem_inter.mp hy₂).2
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
    have hsplit_card := nbr_S_split_card w o
    have h11_le2 : (w.G'.neighborFinset o ∩ S11_set w).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have h10_le3 : (w.G'.neighborFinset o ∩ S10_set w).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    have h01_le3 : (w.G'.neighborFinset o ∩ S01_set w).card ≤ 3 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
    by_cases h10_pos : 0 < (w.G'.neighborFinset o ∩ S10_set w).card
    · have h01_0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0 := by
        by_contra h01_pos
        exact hno_both ⟨Finset.card_pos.mp h10_pos, Finset.card_pos.mp (Nat.pos_of_ne_zero h01_pos)⟩
      have h11_lt2 : (w.G'.neighborFinset o ∩ S11_set w).card < 2 := by
        by_contra hge2; exact hno_2s11_a (by omega) (Finset.card_pos.mp h10_pos)
      have heq_10 : w.G'.neighborFinset o ∩ S10_set w = S10_set w :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hdeg4 : w.G'.degree o = 4 := by have := deg_O_split w ho; omega
      have hsub10 : S10_set w ⊆ w.G'.neighborFinset o := fun x hx => by
        have : x ∈ w.G'.neighborFinset o ∩ S10_set w := by rw [heq_10]; exact hx
        exact (Finset.mem_inter.mp this).1
      have hdisj01 : Disjoint (w.G'.neighborFinset o) (S01_set w) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hm : x ∈ w.G'.neighborFinset o ∩ S01_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
        rw [Finset.card_eq_zero.mp h01_0] at hm; exact Finset.notMem_empty x hm
      exact Or.inl ⟨hdeg4, hsub10, hdisj01⟩
    · have h10_0 : (w.G'.neighborFinset o ∩ S10_set w).card = 0 := by omega
      have h01_pos : 0 < (w.G'.neighborFinset o ∩ S01_set w).card := by omega
      have h11_lt2 : (w.G'.neighborFinset o ∩ S11_set w).card < 2 := by
        by_contra hge2; exact hno_2s11_b (by omega) (Finset.card_pos.mp h01_pos)
      have heq_01 : w.G'.neighborFinset o ∩ S01_set w = S01_set w :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have hdeg4 : w.G'.degree o = 4 := by have := deg_O_split w ho; omega
      have hsub01 : S01_set w ⊆ w.G'.neighborFinset o := fun x hx => by
        have : x ∈ w.G'.neighborFinset o ∩ S01_set w := by rw [heq_01]; exact hx
        exact (Finset.mem_inter.mp this).1
      have hdisj10 : Disjoint (w.G'.neighborFinset o) (S10_set w) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hm : x ∈ w.G'.neighborFinset o ∩ S10_set w := Finset.mem_inter.mpr ⟨hx1, hx2⟩
        rw [Finset.card_eq_zero.mp h10_0] at hm; exact Finset.notMem_empty x hm
      exact Or.inr ⟨hdeg4, hsub01, hdisj10⟩
  have hno_two_S10 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
      S10_set w ⊆ w.G'.neighborFinset o₁ → S10_set w ⊆ w.G'.neighborFinset o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne hs1 hs2
    obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < (S10_set w).card)
    have hsub : ∀ {o : Fin w.n'}, S10_set w ⊆ w.G'.neighborFinset o →
        2 ≤ (((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase a₁).card := by
      intro o hso
      have hss : (S10_set w).erase a₁ ⊆
          ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase a₁ := by
        intro x hx
        have hx10 := (Finset.mem_erase.mp hx).2
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hso hx10, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
           (Finset.mem_filter.mp hx10).1⟩⟩
      have her := Finset.card_erase_of_mem ha₁
      have := Finset.card_le_card hss
      omega
    exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt ho₁ ho₂ hne (Finset.mem_filter.mp ha₁).1
      ((w.G'.mem_neighborFinset o₁ a₁).mp (hs1 ha₁))
      ((w.G'.mem_neighborFinset o₂ a₁).mp (hs2 ha₁))
      (hsub hs1) (by have := hsub hs2; omega)
  have hno_two_S01 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
      S01_set w ⊆ w.G'.neighborFinset o₁ → S01_set w ⊆ w.G'.neighborFinset o₂ → False := by
    intro o₁ o₂ ho₁ ho₂ hne hs1 hs2
    obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < (S01_set w).card)
    have hsub : ∀ {o : Fin w.n'}, S01_set w ⊆ w.G'.neighborFinset o →
        2 ≤ (((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase b₁).card := by
      intro o hso
      have hss : (S01_set w).erase b₁ ⊆
          ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase b₁ := by
        intro x hx
        have hx01 := (Finset.mem_erase.mp hx).2
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨hso hx01, (w.G'.mem_neighborFinset v1 x).mpr (Finset.mem_filter.mp hx01).2.2⟩,
           (Finset.mem_filter.mp hx01).1⟩⟩
      have her := Finset.card_erase_of_mem hb₁
      have := Finset.card_le_card hss
      omega
    exact c6free_shared_S_anchor_card_lt w hC6 hv1_lt ho₁ ho₂ hne (Finset.mem_filter.mp hb₁).1
      ((w.G'.mem_neighborFinset o₁ b₁).mp (hs1 hb₁))
      ((w.G'.mem_neighborFinset o₂ b₁).mp (hs2 hb₁))
      (hsub hs1) (by have := hsub hs2; omega)
  have hO_le2 : (O_set w).card ≤ 2 := by
    by_contra hgt2
    obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (O_set w).card)
    have hrem : 0 < (((O_set w).erase o₁).erase o₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, ho₂⟩),
          Finset.card_erase_of_mem ho₁]; omega
    obtain ⟨o₃, ho3_er⟩ := Finset.card_pos.mp hrem
    have ho32 := (Finset.mem_erase.mp ho3_er).1
    have ho31 := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).1
    have ho₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).2
    rcases hO_classify o₁ ho₁ with ⟨_, h10_1, _⟩ | ⟨_, h01_1, _⟩ <;>
    rcases hO_classify o₂ ho₂ with ⟨_, h10_2, _⟩ | ⟨_, h01_2, _⟩
    · exact hno_two_S10 ho₁ ho₂ ho12 h10_1 h10_2
    · rcases hO_classify o₃ ho₃ with ⟨_, h10_3, _⟩ | ⟨_, h01_3, _⟩
      · exact hno_two_S10 ho₁ ho₃ ho31.symm h10_1 h10_3
      · exact hno_two_S01 ho₂ ho₃ ho32.symm h01_2 h01_3
    · rcases hO_classify o₃ ho₃ with ⟨_, h10_3, _⟩ | ⟨_, h01_3, _⟩
      · exact hno_two_S10 ho₂ ho₃ ho32.symm h10_2 h10_3
      · exact hno_two_S01 ho₁ ho₃ ho31.symm h01_1 h01_3
    · exact hno_two_S01 ho₁ ho₂ ho12 h01_1 h01_2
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
  rcases hO_classify o ho with ⟨hdeg_o, h10_sub, hdisj01⟩ | ⟨hdeg_o, h01_sub, hdisj10⟩
  · have hs_deg6 : w.G'.degree s = 6 := by omega
    have hinter0 : (w.G'.neighborFinset s ∩ w.G'.neighborFinset o).card = 0 := by omega
    have hinter_disj : Disjoint (w.G'.neighborFinset s) (w.G'.neighborFinset o) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset s ∩ w.G'.neighborFinset o := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp hinter0] at hm; exact Finset.notMem_empty x hm
    rcases S_set_mem_partition w hs_S with hs11 | hs10 | hs01
    · have hno_01 : ∀ b ∈ S01_set w, ¬ w.G'.Adj s b := by
        intro b hb hsb
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (S10_set w).card)
        exact c6free_no_S10_o_S10_S01_cycle w hC6 (Finset.mem_filter.mp ha).1 hs_S
          (Finset.mem_filter.mp hb).1
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) (h ▸ hs11) ha)
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha (h ▸ hb))
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hs11 (h ▸ hb))
          ho (Finset.mem_filter.mp ha).2.1
          ((w.G'.mem_neighborFinset o a).mp (h10_sub ha)).symm
          hso_adj.symm hsb (Finset.mem_filter.mp hb).2.2.symm
      have hsub_Ns : w.G'.neighborFinset s ⊆
          ({v0, v1} : Finset (Fin w.n')) ∪ ((S11_set w).erase s) ∪ O_set w := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        have hne_sy : y ≠ s := (w.G'.ne_of_adj hsy).symm
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          by_cases hy0 : y.1 = 0
          · have : y = v0 := Fin.ext hy0; simp [this]
          · have : y = v1 := Fin.ext (by dsimp [v1]; omega); simp [this]
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne_sy, hy11⟩))
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (h10_sub hy10)) False.elim
            · exact absurd hsy (hno_01 y hy01)
          · exact Finset.mem_union_right _ (mem_O_set.mpr (by omega))
      have hcard_le := Finset.card_le_card hsub_Ns
      have h1 := Finset.card_union_le (({v0, v1} : Finset (Fin w.n')) ∪ (S11_set w).erase s) (O_set w)
      have h2 := Finset.card_union_le ({v0, v1} : Finset (Fin w.n')) ((S11_set w).erase s)
      have hcp : ({v0, v1} : Finset (Fin w.n')).card = 2 :=
        Finset.card_pair (Fin.ne_of_val_ne (by change 0 ≠ 1; omega))
      have her := Finset.card_erase_of_mem hs11
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le; omega
    · have hS11_pos : 0 < (w.G'.neighborFinset o ∩ S11_set w).card := by
        have hsp_S := nbr_S_split_card w o
        have h01_0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj01)
        have h10_sub' : (S10_set w).card ≤ (w.G'.neighborFinset o ∩ S10_set w).card :=
          Finset.card_le_card (Finset.subset_inter h10_sub (Subset.refl _))
        have h10_le' : (w.G'.neighborFinset o ∩ S10_set w).card ≤ (S10_set w).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hnoO : (w.G'.neighborFinset o ∩ O_set w).card = 0 := by
          by_contra hne
          obtain ⟨o', ho'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
          exact c6free_no_O_edge_rge10 w hC6 (by omega) ho (Finset.mem_inter.mp ho').2
            ((w.G'.mem_neighborFinset o o').mp (Finset.mem_inter.mp ho').1)
        have hsp_O := deg_O_split w ho
        omega
      obtain ⟨x_o, hx_o⟩ := Finset.card_pos.mp hS11_pos
      have hx_o11 := (Finset.mem_inter.mp hx_o).2
      have hno_O_other : ∀ o' ∈ O_set w, o' ≠ o → ¬ w.G'.Adj s o' := by
        intro o' ho' hne hadj
        rcases hO_classify o' ho' with ⟨_, h10', _⟩ | ⟨_, _, hdisj10'⟩
        · exact hno_two_S10 ho ho' hne.symm h10_sub h10'
        · exact Finset.disjoint_left.mp hdisj10' ((w.G'.mem_neighborFinset o' s).mpr hadj.symm) hs10
      have hsub_Ns : w.G'.neighborFinset s ⊆
          {v0} ∪ ((S11_set w).erase x_o) ∪ S01_set w ∪ {o} := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          by_cases hy0 : y.1 = 0
          · exact Finset.mem_singleton.mpr (Fin.ext hy0)
          · have hy1 : y = v1 := Fin.ext (by dsimp [v1]; omega)
            rw [hy1] at hsy
            exact absurd hsy.symm (Finset.mem_filter.mp hs10).2.2
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · have hy_ne_xo : y ≠ x_o := fun h =>
                Finset.disjoint_left.mp hinter_disj hy (h ▸ (Finset.mem_inter.mp hx_o).1)
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy_ne_xo, hy11⟩)))
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (h10_sub hy10)) False.elim
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy01)
          · by_cases hyo : y = o
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hyo)
            · exact absurd hsy (hno_O_other y (mem_O_set.mpr (by omega)) hyo)
      have h1 := Finset.card_union_le ({v0} ∪ (S11_set w).erase x_o ∪ S01_set w) {o}
      have h2 := Finset.card_union_le ({v0} ∪ (S11_set w).erase x_o) (S01_set w)
      have h3 := Finset.card_union_le ({v0} : Finset (Fin w.n')) ((S11_set w).erase x_o)
      have hcv0 : ({v0} : Finset (Fin w.n')).card = 1 := Finset.card_singleton v0
      have hco : ({o} : Finset (Fin w.n')).card = 1 := Finset.card_singleton o
      have her := Finset.card_erase_of_mem hx_o11
      have hcard_le := Finset.card_le_card hsub_Ns
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le
      have hNs_eq : w.G'.neighborFinset s = {v0} ∪ ((S11_set w).erase x_o) ∪ S01_set w ∪ {o} :=
        Finset.eq_of_subset_of_card_le hsub_Ns (by rw [w.G'.card_neighborFinset_eq_degree]; omega)
      obtain ⟨b, hb01⟩ := Finset.card_pos.mp (by omega : 0 < (S01_set w).card)
      have hsb : w.G'.Adj s b := (w.G'.mem_neighborFinset s b).mp (by
        rw [hNs_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hb01))
      have her10 : 0 < ((S10_set w).erase s).card := by rw [Finset.card_erase_of_mem hs10]; omega
      obtain ⟨a, ha_er⟩ := Finset.card_pos.mp her10
      have has : a ≠ s := (Finset.mem_erase.mp ha_er).1
      have ha10 : a ∈ S10_set w := (Finset.mem_erase.mp ha_er).2
      exact c6free_no_S10_o_S10_S01_cycle w hC6 (Finset.mem_filter.mp ha10).1 hs_S
        (Finset.mem_filter.mp hb01).1 has
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb01))
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hs10 (h ▸ hb01))
        ho (Finset.mem_filter.mp ha10).2.1
        ((w.G'.mem_neighborFinset o a).mp (h10_sub ha10)).symm
        hso_adj.symm hsb (Finset.mem_filter.mp hb01).2.2.symm
    · exact absurd hs_in_o (Finset.disjoint_right.mp hdisj01 hs01)
  · have hs_deg6 : w.G'.degree s = 6 := by omega
    have hinter0 : (w.G'.neighborFinset s ∩ w.G'.neighborFinset o).card = 0 := by omega
    have hinter_disj : Disjoint (w.G'.neighborFinset s) (w.G'.neighborFinset o) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hm : x ∈ w.G'.neighborFinset s ∩ w.G'.neighborFinset o := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [Finset.card_eq_zero.mp hinter0] at hm; exact Finset.notMem_empty x hm
    rcases S_set_mem_partition w hs_S with hs11 | hs10 | hs01
    · have hno_10 : ∀ a ∈ S10_set w, ¬ w.G'.Adj s a := by
        intro a ha hsa
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S01_set w).card)
        exact c6free_no_S01_o_S01_S10_cycle w hC6 (Finset.mem_filter.mp ha).1 hs_S
          (Finset.mem_filter.mp hb).1
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S10 w) hs11 (h ▸ ha))
          (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha (h ▸ hb))
          (fun h => Finset.disjoint_left.mp (S11_disjoint_S01 w) hs11 (h ▸ hb))
          ho (Finset.mem_filter.mp hb).2.2
          ((w.G'.mem_neighborFinset o b).mp (h01_sub hb)).symm
          hso_adj.symm hsa (Finset.mem_filter.mp ha).2.1.symm
      have hsub_Ns : w.G'.neighborFinset s ⊆
          ({v0, v1} : Finset (Fin w.n')) ∪ ((S11_set w).erase s) ∪ O_set w := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        have hne_sy : y ≠ s := (w.G'.ne_of_adj hsy).symm
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          by_cases hy0 : y.1 = 0
          · have : y = v0 := Fin.ext hy0; simp [this]
          · have : y = v1 := Fin.ext (by dsimp [v1]; omega); simp [this]
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne_sy, hy11⟩))
            · exact absurd hsy (hno_10 y hy10)
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (h01_sub hy01)) False.elim
          · exact Finset.mem_union_right _ (mem_O_set.mpr (by omega))
      have hcard_le := Finset.card_le_card hsub_Ns
      have h1 := Finset.card_union_le (({v0, v1} : Finset (Fin w.n')) ∪ (S11_set w).erase s) (O_set w)
      have h2 := Finset.card_union_le ({v0, v1} : Finset (Fin w.n')) ((S11_set w).erase s)
      have hcp : ({v0, v1} : Finset (Fin w.n')).card = 2 :=
        Finset.card_pair (Fin.ne_of_val_ne (by change 0 ≠ 1; omega))
      have her := Finset.card_erase_of_mem hs11
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le; omega
    · exact absurd hs_in_o (Finset.disjoint_right.mp hdisj10 hs10)
    · have hS11_pos : 0 < (w.G'.neighborFinset o ∩ S11_set w).card := by
        have hsp_S := nbr_S_split_card w o
        have h10_0 : (w.G'.neighborFinset o ∩ S10_set w).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj10)
        have h01_sub' : (S01_set w).card ≤ (w.G'.neighborFinset o ∩ S01_set w).card :=
          Finset.card_le_card (Finset.subset_inter h01_sub (Subset.refl _))
        have h01_le' : (w.G'.neighborFinset o ∩ S01_set w).card ≤ (S01_set w).card :=
          Finset.card_le_card Finset.inter_subset_right
        have hnoO : (w.G'.neighborFinset o ∩ O_set w).card = 0 := by
          by_contra hne
          obtain ⟨o', ho'⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
          exact c6free_no_O_edge_rge10 w hC6 (by omega) ho (Finset.mem_inter.mp ho').2
            ((w.G'.mem_neighborFinset o o').mp (Finset.mem_inter.mp ho').1)
        have hsp_O := deg_O_split w ho
        omega
      obtain ⟨x_o, hx_o⟩ := Finset.card_pos.mp hS11_pos
      have hx_o11 := (Finset.mem_inter.mp hx_o).2
      have hno_O_other : ∀ o' ∈ O_set w, o' ≠ o → ¬ w.G'.Adj s o' := by
        intro o' ho' hne hadj
        rcases hO_classify o' ho' with ⟨_, _, hdisj01'⟩ | ⟨_, h01', _⟩
        · exact Finset.disjoint_left.mp hdisj01' ((w.G'.mem_neighborFinset o' s).mpr hadj.symm) hs01
        · exact hno_two_S01 ho ho' hne.symm h01_sub h01'
      have hsub_Ns : w.G'.neighborFinset s ⊆
          {v1} ∪ ((S11_set w).erase x_o) ∪ S10_set w ∪ {o} := by
        intro y hy
        have hsy := (w.G'.mem_neighborFinset s y).mp hy
        by_cases hy2 : y.1 < 2
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          by_cases hy1 : y.1 = 1
          · exact Finset.mem_singleton.mpr (Fin.ext hy1)
          · have hy0 : y = v0 := Fin.ext (by dsimp [v0]; omega)
            rw [hy0] at hsy
            exact absurd hsy.symm (Finset.mem_filter.mp hs01).2.1
        · by_cases hyr : y.1 < w.r₀
          · rcases S_set_mem_partition w (mem_S_set.mpr ⟨by omega, hyr⟩) with hy11 | hy10 | hy01
            · have hy_ne_xo : y ≠ x_o := fun h =>
                Finset.disjoint_left.mp hinter_disj hy (h ▸ (Finset.mem_inter.mp hx_o).1)
              exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hy_ne_xo, hy11⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ hy10)
            · exact absurd (Finset.disjoint_left.mp hinter_disj hy (h01_sub hy01)) False.elim
          · by_cases hyo : y = o
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hyo)
            · exact absurd hsy (hno_O_other y (mem_O_set.mpr (by omega)) hyo)
      have h1 := Finset.card_union_le ({v1} ∪ (S11_set w).erase x_o ∪ S10_set w) {o}
      have h2 := Finset.card_union_le ({v1} ∪ (S11_set w).erase x_o) (S10_set w)
      have h3 := Finset.card_union_le ({v1} : Finset (Fin w.n')) ((S11_set w).erase x_o)
      have hcv1 : ({v1} : Finset (Fin w.n')).card = 1 := Finset.card_singleton v1
      have hco : ({o} : Finset (Fin w.n')).card = 1 := Finset.card_singleton o
      have her := Finset.card_erase_of_mem hx_o11
      have hcard_le := Finset.card_le_card hsub_Ns
      rw [w.G'.card_neighborFinset_eq_degree] at hcard_le
      have hNs_eq : w.G'.neighborFinset s = {v1} ∪ ((S11_set w).erase x_o) ∪ S10_set w ∪ {o} :=
        Finset.eq_of_subset_of_card_le hsub_Ns (by rw [w.G'.card_neighborFinset_eq_degree]; omega)
      obtain ⟨a, ha10⟩ := Finset.card_pos.mp (by omega : 0 < (S10_set w).card)
      have hsa : w.G'.Adj s a := (w.G'.mem_neighborFinset s a).mp (by
        rw [hNs_eq]; exact Finset.mem_union_left _ (Finset.mem_union_right _ ha10))
      have her01 : 0 < ((S01_set w).erase s).card := by rw [Finset.card_erase_of_mem hs01]; omega
      obtain ⟨b, hb_er⟩ := Finset.card_pos.mp her01
      have hbs : b ≠ s := (Finset.mem_erase.mp hb_er).1
      have hb01 : b ∈ S01_set w := (Finset.mem_erase.mp hb_er).2
      exact c6free_no_S01_o_S01_S10_cycle w hC6 (Finset.mem_filter.mp ha10).1 hs_S
        (Finset.mem_filter.mp hb01).1
        (Ne.symm fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) (h ▸ ha10) hs01)
        (fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) ha10 (h ▸ hb01))
        hbs.symm ho (Finset.mem_filter.mp hb01).2.2
        ((w.G'.mem_neighborFinset o b).mp (h01_sub hb01)).symm
        hso_adj.symm hsa (Finset.mem_filter.mp ha10).2.1.symm

private lemma e2_O_le_two_r10_rw (w : ReducedWitness 6 21) (hC6 : C6Free w.G')
    (hr10 : w.r₀ = 10) :
    (O_set w).card ≤ 2 := by
  have hpart := S_partition_card w
  have h10 := S11_add_S10_le w
  have h01 := S11_add_S01_le w
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hv0_lt : v0.1 < 2 := by dsimp [v0]; omega
  have hv1_lt : v1.1 < 2 := by dsimp [v1]; omega
  by_cases hk2 : 2 ≤ (S11_set w).card
  · rw [e2_O_empty_r10_k11_ge2_rw w hC6 hr10 hk2]; omega
  · by_cases hk1_eq : (S11_set w).card = 1
    · obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (S11_set w).card)
      have hsplit : ∀ o ∈ O_set w,
          3 ≤ (w.G'.neighborFinset o ∩ S10_set w).card ∨
          3 ≤ (w.G'.neighborFinset o ∩ S01_set w).card := by
        intro o ho
        have hd := deg_S_ge_of_rge10 w hC6 (by omega) ho
        have hsp_S := nbr_S_split_card w o
        have h11_le1 : (w.G'.neighborFinset o ∩ S11_set w).card ≤ 1 :=
          le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
        have hno_both : ¬ ((w.G'.neighborFinset o ∩ S10_set w).Nonempty ∧
            (w.G'.neighborFinset o ∩ S01_set w).Nonempty) := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          have ha10 := (Finset.mem_inter.mp ha).2
          have hb01 := (Finset.mem_inter.mp hb).2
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
        by_cases h10_pos : 0 < (w.G'.neighborFinset o ∩ S10_set w).card
        · have h01_0 : (w.G'.neighborFinset o ∩ S01_set w).card = 0 := by
            by_contra h01_pos
            exact hno_both ⟨Finset.card_pos.mp h10_pos, Finset.card_pos.mp (Nat.pos_of_ne_zero h01_pos)⟩
          exact Or.inl (by omega)
        · have h10_0 : (w.G'.neighborFinset o ∩ S10_set w).card = 0 := by omega
          exact Or.inr (by omega)
      have hno2_10 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
          3 ≤ (w.G'.neighborFinset o₁ ∩ S10_set w).card →
          3 ≤ (w.G'.neighborFinset o₂ ∩ S10_set w).card → False := by
        intro o₁ o₂ ho₁ ho₂ hne h1 h2
        have hinter : ((w.G'.neighborFinset o₁ ∩ S10_set w) ∩ (w.G'.neighborFinset o₂ ∩ S10_set w)).Nonempty := by
          have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
            (w.G'.neighborFinset o₁ ∩ S10_set w) ∪ (w.G'.neighborFinset o₂ ∩ S10_set w) ⊆ S10_set w)
          have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S10_set w)
            (w.G'.neighborFinset o₂ ∩ S10_set w)
          exact Finset.card_pos.mp (by omega)
        obtain ⟨c, hc⟩ := hinter
        have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
        have hsub : ∀ {o : Fin w.n'}, (w.G'.neighborFinset o ∩ S10_set w).erase c ⊆
            ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c := by
          intro o x hx
          have hxm := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_inter.mpr
            ⟨Finset.mem_inter.mpr ⟨hxm.1, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hxm.2).2.1⟩,
             (Finset.mem_filter.mp hxm.2).1⟩⟩
        have her1 := Finset.card_erase_add_one hc1
        have her2 := Finset.card_erase_add_one hc2
        exact c6free_shared_S_anchor_card_lt w hC6 hv0_lt ho₁ ho₂ hne
          (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
          ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
          ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
          (by have := Finset.card_le_card (hsub (o := o₁)); omega)
          (by have := Finset.card_le_card (hsub (o := o₂)); omega)
      have hno2_01 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
          3 ≤ (w.G'.neighborFinset o₁ ∩ S01_set w).card →
          3 ≤ (w.G'.neighborFinset o₂ ∩ S01_set w).card → False := by
        intro o₁ o₂ ho₁ ho₂ hne h1 h2
        have hinter : ((w.G'.neighborFinset o₁ ∩ S01_set w) ∩ (w.G'.neighborFinset o₂ ∩ S01_set w)).Nonempty := by
          have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
            (w.G'.neighborFinset o₁ ∩ S01_set w) ∪ (w.G'.neighborFinset o₂ ∩ S01_set w) ⊆ S01_set w)
          have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S01_set w)
            (w.G'.neighborFinset o₂ ∩ S01_set w)
          exact Finset.card_pos.mp (by omega)
        obtain ⟨c, hc⟩ := hinter
        have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
        have hsub : ∀ {o : Fin w.n'}, (w.G'.neighborFinset o ∩ S01_set w).erase c ⊆
            ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c := by
          intro o x hx
          have hxm := Finset.mem_inter.mp (Finset.mem_erase.mp hx).2
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_inter.mpr
            ⟨Finset.mem_inter.mpr ⟨hxm.1, (w.G'.mem_neighborFinset v1 x).mpr (Finset.mem_filter.mp hxm.2).2.2⟩,
             (Finset.mem_filter.mp hxm.2).1⟩⟩
        have her1 := Finset.card_erase_add_one hc1
        have her2 := Finset.card_erase_add_one hc2
        exact c6free_shared_S_anchor_card_lt w hC6 hv1_lt ho₁ ho₂ hne
          (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
          ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
          ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
          (by have := Finset.card_le_card (hsub (o := o₁)); omega)
          (by have := Finset.card_le_card (hsub (o := o₂)); omega)
      by_contra hgt2
      obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (O_set w).card)
      have hrem : 0 < (((O_set w).erase o₁).erase o₂).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, ho₂⟩),
            Finset.card_erase_of_mem ho₁]; omega
      obtain ⟨o₃, ho3_er⟩ := Finset.card_pos.mp hrem
      have ho32 := (Finset.mem_erase.mp ho3_er).1
      have ho31 := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).1
      have ho₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).2
      rcases hsplit o₁ ho₁ with h1a | h1b <;>
      rcases hsplit o₂ ho₂ with h2a | h2b <;>
      rcases hsplit o₃ ho₃ with h3a | h3b
      · exact hno2_10 ho₁ ho₂ ho12 h1a h2a
      · exact hno2_10 ho₁ ho₂ ho12 h1a h2a
      · exact hno2_10 ho₁ ho₃ ho31.symm h1a h3a
      · exact hno2_01 ho₂ ho₃ ho32.symm h2b h3b
      · exact hno2_10 ho₂ ho₃ ho32.symm h2a h3a
      · exact hno2_01 ho₁ ho₃ ho31.symm h1b h3b
      · exact hno2_01 ho₁ ho₂ ho12 h1b h2b
      · exact hno2_01 ho₁ ho₂ ho12 h1b h2b
    · have hS11_0 : (S11_set w).card = 0 := by omega
      have hS_8 : (S_set w).card = 8 := by rw [S_set_card]; omega
      have hsplit_S : ∀ o : Fin w.n', (w.G'.neighborFinset o ∩ S_set w).card =
          (w.G'.neighborFinset o ∩ S10_set w).card + (w.G'.neighborFinset o ∩ S01_set w).card := by
        intro o
        have hsp := nbr_S_split_card w o
        have h11_0 : (w.G'.neighborFinset o ∩ S11_set w).card = 0 := by
          have := Finset.card_le_card (Finset.inter_subset_right : w.G'.neighborFinset o ∩ S11_set w ⊆ S11_set w); omega
        omega
      have hshared_excl : ∀ {o₁ o₂ c : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ →
          c ∈ S_set w → w.G'.Adj o₁ c → w.G'.Adj o₂ c →
          ((3 ≤ (w.G'.neighborFinset o₁ ∩ S10_set w).card ∧
            (w.G'.neighborFinset o₂ ∩ S10_set w).card ≤ 1 ∧
            3 ≤ (w.G'.neighborFinset o₂ ∩ S01_set w).card ∧
            (w.G'.neighborFinset o₁ ∩ S01_set w).card ≤ 1) ∨
           (3 ≤ (w.G'.neighborFinset o₂ ∩ S10_set w).card ∧
            (w.G'.neighborFinset o₁ ∩ S10_set w).card ≤ 1 ∧
            3 ≤ (w.G'.neighborFinset o₁ ∩ S01_set w).card ∧
            (w.G'.neighborFinset o₂ ∩ S01_set w).card ≤ 1)) := by
        intro o₁ o₂ c ho₁ ho₂ hne hcS ho1c ho2c
        have hd1 := deg_S_ge_of_rge10 w hC6 (by omega) ho₁
        have hd2 := deg_S_ge_of_rge10 w hC6 (by omega) ho₂
        have hc1_mem : c ∈ w.G'.neighborFinset o₁ ∩ S_set w :=
          Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₁ c).mpr ho1c, hcS⟩
        have hc2_mem : c ∈ w.G'.neighborFinset o₂ ∩ S_set w :=
          Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o₂ c).mpr ho2c, hcS⟩
        let A₁ := ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c
        let A₂ := ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c
        let B₁ := ((w.G'.neighborFinset o₁ ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c
        let B₂ := ((w.G'.neighborFinset o₂ ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c
        have hsum1 : 3 ≤ A₁.card + B₁.card := by
          have her := Finset.card_erase_add_one hc1_mem
          have hle := Finset.card_le_card (erase_c_split_anchors w o₁ c)
          have hu := Finset.card_union_le A₁ B₁
          dsimp [A₁, B₁, v0, v1] at hu ⊢; omega
        have hsum2 : 3 ≤ A₂.card + B₂.card := by
          have her := Finset.card_erase_add_one hc2_mem
          have hle := Finset.card_le_card (erase_c_split_anchors w o₂ c)
          have hu := Finset.card_union_le A₂ B₂
          dsimp [A₂, B₂, v0, v1] at hu ⊢; omega
        have A_eq_10 : ∀ {o : Fin w.n'},
            ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v0) ∩ S_set w).erase c =
            (w.G'.neighborFinset o ∩ S10_set w).erase c := by
          intro o; ext x; simp only [Finset.mem_erase, Finset.mem_inter, ne_eq]
          refine and_congr_right fun _ => ?_
          constructor
          · rintro ⟨⟨hxN, hx0⟩, hxS⟩
            rcases S_set_mem_partition w hxS with h11 | h10 | h01
            · exfalso; have := Finset.card_pos.mpr ⟨x, h11⟩; omega
            · exact ⟨hxN, h10⟩
            · exfalso; exact (Finset.mem_filter.mp h01).2.1 ((w.G'.mem_neighborFinset v0 x).mp hx0)
          · rintro ⟨hxN, hx10⟩
            exact ⟨⟨hxN, (w.G'.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx10).2.1⟩,
              (Finset.mem_filter.mp hx10).1⟩
        have B_eq_01 : ∀ {o : Fin w.n'},
            ((w.G'.neighborFinset o ∩ w.G'.neighborFinset v1) ∩ S_set w).erase c =
            (w.G'.neighborFinset o ∩ S01_set w).erase c := by
          intro o; ext x; simp only [Finset.mem_erase, Finset.mem_inter, ne_eq]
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
        have hdA := c6free_common_S_nbr_anchor_dichotomy w hC6 hv0_lt ho₁ ho₂ hne hcS ho1c ho2c
        have hdB := c6free_common_S_nbr_anchor_dichotomy w hC6 hv1_lt ho₁ ho₂ hne hcS ho1c ho2c
        have he10_1 := Finset.card_erase_le (a := c) (s := w.G'.neighborFinset o₁ ∩ S10_set w)
        have he10_2 := Finset.card_erase_le (a := c) (s := w.G'.neighborFinset o₂ ∩ S10_set w)
        have he01_1 := Finset.card_erase_le (a := c) (s := w.G'.neighborFinset o₁ ∩ S01_set w)
        have he01_2 := Finset.card_erase_le (a := c) (s := w.G'.neighborFinset o₂ ∩ S01_set w)
        have hce10_1 : (w.G'.neighborFinset o₁ ∩ S10_set w).card ≤
            ((w.G'.neighborFinset o₁ ∩ S10_set w).erase c).card + 1 := by
          have := Finset.pred_card_le_card_erase (a := c) (s := w.G'.neighborFinset o₁ ∩ S10_set w)
          omega
        have hce10_2 : (w.G'.neighborFinset o₂ ∩ S10_set w).card ≤
            ((w.G'.neighborFinset o₂ ∩ S10_set w).erase c).card + 1 := by
          have := Finset.pred_card_le_card_erase (a := c) (s := w.G'.neighborFinset o₂ ∩ S10_set w)
          omega
        have hce01_1 : (w.G'.neighborFinset o₁ ∩ S01_set w).card ≤
            ((w.G'.neighborFinset o₁ ∩ S01_set w).erase c).card + 1 := by
          have := Finset.pred_card_le_card_erase (a := c) (s := w.G'.neighborFinset o₁ ∩ S01_set w)
          omega
        have hce01_2 : (w.G'.neighborFinset o₂ ∩ S01_set w).card ≤
            ((w.G'.neighborFinset o₂ ∩ S01_set w).erase c).card + 1 := by
          have := Finset.pred_card_le_card_erase (a := c) (s := w.G'.neighborFinset o₂ ∩ S01_set w)
          omega
        dsimp only [A₁, A₂] at hdA hsum1 hsum2; dsimp only [B₁, B₂] at hdB hsum1 hsum2
        simp only [A_eq_10] at hdA hsum1 hsum2
        simp only [B_eq_01] at hdB hsum1 hsum2
        rcases hdA with hA1 | hA2 | ⟨u, hu1, hu2⟩ <;>
        rcases hdB with hB1 | hB2 | ⟨v, hv1, hv2⟩
        · change _ = ∅ at hA1; change _ = ∅ at hB1; rw [hA1, Finset.card_empty] at hsum1; rw [hB1, Finset.card_empty] at hsum1; omega
        · change _ = ∅ at hA1; change _ = ∅ at hB2
          rw [hA1, Finset.card_empty] at hsum1 hce10_1; rw [hB2, Finset.card_empty] at hsum2 hce01_2; exact Or.inr (by omega)
        · change _ = ∅ at hA1; change _ = {v} at hv1; rw [hA1, Finset.card_empty] at hsum1; rw [hv1, Finset.card_singleton] at hsum1; omega
        · change _ = ∅ at hA2; change _ = ∅ at hB1
          rw [hA2, Finset.card_empty] at hsum2 hce10_2; rw [hB1, Finset.card_empty] at hsum1 hce01_1; exact Or.inl (by omega)
        · change _ = ∅ at hA2; change _ = ∅ at hB2; rw [hA2, Finset.card_empty] at hsum2; rw [hB2, Finset.card_empty] at hsum2; omega
        · change _ = ∅ at hA2; change _ = {v} at hv2; rw [hA2, Finset.card_empty] at hsum2; rw [hv2, Finset.card_singleton] at hsum2; omega
        · change _ = {u} at hu1; change _ = ∅ at hB1; rw [hu1, Finset.card_singleton] at hsum1; rw [hB1, Finset.card_empty] at hsum1; omega
        · change _ = {u} at hu2; change _ = ∅ at hB2; rw [hu2, Finset.card_singleton] at hsum2; rw [hB2, Finset.card_empty] at hsum2; omega
        · change _ = {u} at hu1; change _ = {v} at hv1; rw [hu1, Finset.card_singleton] at hsum1; rw [hv1, Finset.card_singleton] at hsum1; omega
      let P0 : Fin w.n' → Prop := fun o => 3 ≤ (w.G'.neighborFinset o ∩ S10_set w).card
      let P1 : Fin w.n' → Prop := fun o => 3 ≤ (w.G'.neighborFinset o ∩ S01_set w).card
      have hno2_P0 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → P0 o₁ → P0 o₂ → False := by
        intro o₁ o₂ ho₁ ho₂ hne h1 h2
        dsimp only [P0] at h1 h2
        have hinter : ((w.G'.neighborFinset o₁ ∩ S10_set w) ∩ (w.G'.neighborFinset o₂ ∩ S10_set w)).Nonempty := by
          have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
            (w.G'.neighborFinset o₁ ∩ S10_set w) ∪ (w.G'.neighborFinset o₂ ∩ S10_set w) ⊆ S10_set w)
          have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S10_set w)
            (w.G'.neighborFinset o₂ ∩ S10_set w)
          exact Finset.card_pos.mp (by omega)
        obtain ⟨c, hc⟩ := hinter
        have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
        rcases hshared_excl ho₁ ho₂ hne (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
            ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
            ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1) with h | h <;> omega
      have hno2_P1 : ∀ {o₁ o₂ : Fin w.n'}, o₁ ∈ O_set w → o₂ ∈ O_set w → o₁ ≠ o₂ → P1 o₁ → P1 o₂ → False := by
        intro o₁ o₂ ho₁ ho₂ hne h1 h2
        dsimp only [P1] at h1 h2
        have hinter : ((w.G'.neighborFinset o₁ ∩ S01_set w) ∩ (w.G'.neighborFinset o₂ ∩ S01_set w)).Nonempty := by
          have hle := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
            (w.G'.neighborFinset o₁ ∩ S01_set w) ∪ (w.G'.neighborFinset o₂ ∩ S01_set w) ⊆ S01_set w)
          have hie := Finset.card_union_add_card_inter (w.G'.neighborFinset o₁ ∩ S01_set w)
            (w.G'.neighborFinset o₂ ∩ S01_set w)
          exact Finset.card_pos.mp (by omega)
        obtain ⟨c, hc⟩ := hinter
        have hc1 := (Finset.mem_inter.mp hc).1; have hc2 := (Finset.mem_inter.mp hc).2
        rcases hshared_excl ho₁ ho₂ hne (Finset.mem_filter.mp (Finset.mem_inter.mp hc1).2).1
            ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc1).1)
            ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1) with h | h <;> omega
      by_contra hgt2
      by_cases hbal : ∃ ob ∈ O_set w, ¬ P0 ob ∧ ¬ P1 ob
      · obtain ⟨ob, hob, hnb0, hnb1⟩ := hbal
        dsimp only [P0, P1] at hnb0 hnb1
        have hdb := deg_S_ge_of_rge10 w hC6 (by omega) hob
        have hspb := hsplit_S ob
        have hcb4 : (w.G'.neighborFinset ob ∩ S_set w).card = 4 := by omega
        have hrem_ge2 : 2 ≤ ((O_set w).erase ob).card := by rw [Finset.card_erase_of_mem hob]; omega
        obtain ⟨o₂, ho₂_er, o₃, ho₃_er, ho23⟩ := Finset.one_lt_card.mp (by omega : 1 < ((O_set w).erase ob).card)
        have ho2_ne : o₂ ≠ ob := (Finset.mem_erase.mp ho₂_er).1
        have ho₂ : o₂ ∈ O_set w := (Finset.mem_erase.mp ho₂_er).2
        have ho3_ne : o₃ ≠ ob := (Finset.mem_erase.mp ho₃_er).1
        have ho₃ : o₃ ∈ O_set w := (Finset.mem_erase.mp ho₃_er).2
        have disj_ob : ∀ o' ∈ O_set w, o' ≠ ob →
            Disjoint (w.G'.neighborFinset ob ∩ S_set w) (w.G'.neighborFinset o' ∩ S_set w) := by
          intro o' ho' hne
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          rcases hshared_excl hob ho' hne.symm (Finset.mem_inter.mp hc1).2
              ((w.G'.mem_neighborFinset ob c).mp (Finset.mem_inter.mp hc1).1)
              ((w.G'.mem_neighborFinset o' c).mp (Finset.mem_inter.mp hc2).1) with h | h <;> omega
        have sub_compl : ∀ o' ∈ O_set w, o' ≠ ob →
            w.G'.neighborFinset o' ∩ S_set w = S_set w \ (w.G'.neighborFinset ob ∩ S_set w) := by
          intro o' ho' hne
          have hsub : w.G'.neighborFinset o' ∩ S_set w ⊆ S_set w \ (w.G'.neighborFinset ob ∩ S_set w) := fun x hx =>
            Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, Finset.disjoint_right.mp (disj_ob o' ho' hne) hx⟩
          have hd' := deg_S_ge_of_rge10 w hC6 (by omega) ho'
          have hdiff := Finset.card_sdiff_add_card_inter (S_set w) (w.G'.neighborFinset ob ∩ S_set w)
          have hinter_eq : S_set w ∩ (w.G'.neighborFinset ob ∩ S_set w) = w.G'.neighborFinset ob ∩ S_set w :=
            Finset.inter_eq_right.mpr Finset.inter_subset_right
          rw [hinter_eq] at hdiff
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        have heq23 : w.G'.neighborFinset o₂ ∩ S_set w = w.G'.neighborFinset o₃ ∩ S_set w :=
          (sub_compl o₂ ho₂ ho2_ne).trans (sub_compl o₃ ho₃ ho3_ne).symm
        have hd2 := deg_S_ge_of_rge10 w hC6 (by omega) ho₂
        obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < (w.G'.neighborFinset o₂ ∩ S_set w).card)
        have hc3 : c ∈ w.G'.neighborFinset o₃ ∩ S_set w := by rw [← heq23]; exact hc2
        have h10_eq : (w.G'.neighborFinset o₂ ∩ S10_set w).card = (w.G'.neighborFinset o₃ ∩ S10_set w).card := by
          congr 1; ext x; simp only [Finset.mem_inter]
          have : x ∈ w.G'.neighborFinset o₂ ∩ S_set w ↔ x ∈ w.G'.neighborFinset o₃ ∩ S_set w := by rw [heq23]
          simp only [Finset.mem_inter] at this
          exact ⟨fun h => ⟨(this.mp ⟨h.1, (Finset.mem_filter.mp h.2).1⟩).1, h.2⟩,
                 fun h => ⟨(this.mpr ⟨h.1, (Finset.mem_filter.mp h.2).1⟩).1, h.2⟩⟩
        rcases hshared_excl ho₂ ho₃ ho23 (Finset.mem_inter.mp hc2).2
            ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc2).1)
            ((w.G'.mem_neighborFinset o₃ c).mp (Finset.mem_inter.mp hc3).1) with h | h <;> omega
      · have hall_PQ : ∀ o ∈ O_set w, P0 o ∨ P1 o := fun o ho => by
          by_cases h0 : P0 o
          · exact Or.inl h0
          · by_cases h1 : P1 o
            · exact Or.inr h1
            · exact absurd ⟨o, ho, h0, h1⟩ hbal
        obtain ⟨o₁, ho₁, o₂, ho₂, ho12⟩ := Finset.one_lt_card.mp (by omega : 1 < (O_set w).card)
        have hrem : 0 < (((O_set w).erase o₁).erase o₂).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ho12.symm, ho₂⟩),
              Finset.card_erase_of_mem ho₁]; omega
        obtain ⟨o₃, ho3_er⟩ := Finset.card_pos.mp hrem
        have ho32 := (Finset.mem_erase.mp ho3_er).1
        have ho31 := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).1
        have ho₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp ho3_er).2).2
        rcases hall_PQ o₁ ho₁ with h1a | h1b <;>
        rcases hall_PQ o₂ ho₂ with h2a | h2b <;>
        rcases hall_PQ o₃ ho₃ with h3a | h3b
        · exact hno2_P0 ho₁ ho₂ ho12 h1a h2a
        · exact hno2_P0 ho₁ ho₂ ho12 h1a h2a
        · exact hno2_P0 ho₁ ho₃ ho31.symm h1a h3a
        · exact hno2_P1 ho₂ ho₃ ho32.symm h2b h3b
        · exact hno2_P0 ho₂ ho₃ ho32.symm h2a h3a
        · exact hno2_P1 ho₁ ho₃ ho31.symm h1b h3b
        · exact hno2_P1 ho₁ ho₂ ho12 h1b h2b
        · exact hno2_P1 ho₁ ho₂ ho12 h1b h2b

theorem e2_O_le_one_r12 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr12 : w.r₀ = 12) :
    (O_set w.toReducedWitness).card ≤ 1 :=
  e2_O_le_one_r12_rw w.toReducedWitness hC6 hr12

theorem e2_O_le_two_r11 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr11 : w.r₀ = 11) :
    (O_set w.toReducedWitness).card ≤ 2 :=
  e2_O_le_two_r11_rw w.toReducedWitness hC6 hr11

theorem e2_O_empty_r10_k11_ge2 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr10 : w.r₀ = 10) (hk11 : 2 ≤ w.k11) :
    (O_set w.toReducedWitness).card = 0 :=
  e2_O_empty_r10_k11_ge2_rw w.toReducedWitness hC6 hr10 (by rw [S11_card_pw w]; exact hk11)

theorem e2_O_le_two_r10 (w : ProfileSortedWitness 6 21) (hC6 : C6Free w.G')
    (hr10 : w.r₀ = 10) :
    (O_set w.toReducedWitness).card ≤ 2 :=
  e2_O_le_two_r10_rw w.toReducedWitness hC6 hr10

end

end D6