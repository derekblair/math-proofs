module

public import D6.Core.Budget_A

/-!
# D6.Core.OPathFree

Generic `(e1)` `P₃`-freeness of `G'[O]` for `C6Free` graphs when `Δ + 3 ≤ r₀`,
plus `S11_set` / `S10_set` / `S01_set` partition helpers for `(e2)` and `(e2-r9)`.
-/

namespace D6

open scoped Classical
open SimpleGraph

@[expose] public section

noncomputable def S11_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  (S_set w).filter fun s =>
    w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s ∧
    w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s

noncomputable def S10_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  (S_set w).filter fun s =>
    w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s ∧
    ¬ w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s

noncomputable def S01_set {Δ T : ℕ} (w : ReducedWitness Δ T) : Finset (Fin w.n') :=
  (S_set w).filter fun s =>
    ¬ w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s ∧
    w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s

lemma S11_card_eq_k11_count {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S11_set w).card = k11_count w := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  unfold S11_set k11_count
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, S_set,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, h0, h1⟩; exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    have hs_ne0 : s ≠ ⟨0, h0_lt⟩ := (w.G'.ne_of_adj h0).symm
    have hs_ne1 : s ≠ ⟨1, h1_lt⟩ := (w.G'.ne_of_adj h1).symm
    have hs2 : 2 ≤ s.1 := by
      have hv0 : s.1 ≠ 0 := fun h => hs_ne0 (Fin.ext h)
      have hv1 : s.1 ≠ 1 := fun h => hs_ne1 (Fin.ext h)
      omega
    have hslt : s.1 < w.r₀ := by
      by_contra hge
      exact (w.hR₀_out s (by omega)).1 h0
    exact ⟨⟨hs2, hslt⟩, h0, h1⟩

lemma S_set_mem_partition {Δ T : ℕ} (w : ReducedWitness Δ T) {s : Fin w.n'}
    (hs : s ∈ S_set w) :
    s ∈ S11_set w ∨ s ∈ S10_set w ∨ s ∈ S01_set w := by
  have hs2 := (mem_S_set.mp hs).1
  have hslt := (mem_S_set.mp hs).2
  have hor := w.hR₀_in s hs2 hslt
  by_cases h0 : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s <;>
  by_cases h1 : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s
  · exact Or.inl (Finset.mem_filter.mpr ⟨hs, h0, h1⟩)
  · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hs, h0, h1⟩))
  · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hs, h0, h1⟩))
  · exfalso; rcases hor with ha | hb <;> contradiction

lemma S11_disjoint_S10 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    Disjoint (S11_set w) (S10_set w) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2

lemma S11_disjoint_S01 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    Disjoint (S11_set w) (S01_set w) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1

lemma S10_disjoint_S01 {Δ T : ℕ} (w : ReducedWitness Δ T) :
    Disjoint (S10_set w) (S01_set w) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1

lemma S_partition_card {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S11_set w).card + (S10_set w).card + (S01_set w).card = w.r₀ - 2 := by
  have hunion : (S11_set w ∪ S10_set w) ∪ S01_set w = S_set w := by
    ext s
    simp only [Finset.mem_union]
    constructor
    · rintro ((h | h) | h)
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · intro hs
      rcases S_set_mem_partition w hs with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hdisj2 : Disjoint (S11_set w ∪ S10_set w) (S01_set w) :=
    Finset.disjoint_union_left.mpr ⟨S11_disjoint_S01 w, S10_disjoint_S01 w⟩
  have hcard := Finset.card_union_of_disjoint hdisj2
  rw [Finset.card_union_of_disjoint (S11_disjoint_S10 w), hunion, S_set_card] at hcard
  exact hcard.symm

lemma S11_add_S10_le {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S11_set w).card + (S10_set w).card ≤ Δ - 1 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hsub : S11_set w ∪ S10_set w ⊆ (w.G'.neighborFinset v0).erase v1 := by
    intro s hs
    have hsS : s ∈ S_set w := by
      rcases Finset.mem_union.mp hs with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hs2 := (mem_S_set.mp hsS).1
    refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [v1]; omega), ?_⟩
    rw [w.G'.mem_neighborFinset]
    rcases Finset.mem_union.mp hs with h | h
    · exact (Finset.mem_filter.mp h).2.1
    · exact (Finset.mem_filter.mp h).2.1
  have h1_mem : v1 ∈ w.G'.neighborFinset v0 :=
    (w.G'.mem_neighborFinset v0 v1).mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem))
  have her := Finset.card_erase_add_one h1_mem
  have hdeg := w.hmaxDeg v0
  rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (S11_disjoint_S10 w)] at hle
  omega

lemma S11_add_S01_le {Δ T : ℕ} (w : ReducedWitness Δ T) :
    (S11_set w).card + (S01_set w).card ≤ Δ - 1 := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have hsub : S11_set w ∪ S01_set w ⊆ (w.G'.neighborFinset v1).erase v0 := by
    intro s hs
    have hsS : s ∈ S_set w := by
      rcases Finset.mem_union.mp hs with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    have hs2 := (mem_S_set.mp hsS).1
    refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [v0]; omega), ?_⟩
    rw [w.G'.mem_neighborFinset]
    rcases Finset.mem_union.mp hs with h | h
    · exact (Finset.mem_filter.mp h).2.2
    · exact (Finset.mem_filter.mp h).2.2
  have h0_mem : v0 ∈ w.G'.neighborFinset v1 :=
    (w.G'.mem_neighborFinset v1 v0).mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)).symm
  have her := Finset.card_erase_add_one h0_mem
  have hdeg := w.hmaxDeg v1
  rw [← w.G'.card_neighborFinset_eq_degree] at hdeg
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (S11_disjoint_S01 w)] at hle
  omega

lemma O_nbr_S_nonempty {Δ T : ℕ} (w : ReducedWitness Δ T) {o : Fin w.n'}
    (ho : o ∈ O_set w) :
    (w.G'.neighborFinset o ∩ S_set w).Nonempty := by
  have ho_ge : w.r₀ ≤ o.1 := mem_O_set.mp ho
  obtain ⟨s, hs2, hslt, hso_C⟩ := w.houtside_to_S o ho_ge
  have hadj : w.G'.Adj o s := ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hso_C)).symm
  exact ⟨s, Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset o s).mpr hadj,
    mem_S_set.mpr ⟨hs2, hslt⟩⟩⟩

lemma deg_O_split {Δ T : ℕ} (w : ReducedWitness Δ T) {o : Fin w.n'}
    (ho : o ∈ O_set w) :
    w.G'.degree o = (w.G'.neighborFinset o ∩ S_set w).card + (w.G'.neighborFinset o ∩ O_set w).card := by
  have ho_ge : w.r₀ ≤ o.1 := mem_O_set.mp ho
  have hno := w.hR₀_out o ho_ge
  rw [← w.G'.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (w.G'.neighborFinset o ∩ S_set w) (w.G'.neighborFinset o ∩ O_set w) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (mem_S_set.mp (Finset.mem_inter.mp hx1).2).2
    have h2 := mem_O_set.mp (Finset.mem_inter.mp hx2).2
    omega
  have hunion : (w.G'.neighborFinset o ∩ S_set w) ∪ (w.G'.neighborFinset o ∩ O_set w) =
      w.G'.neighborFinset o := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, S_set, O_set, Finset.mem_filter,
      Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      by_cases hx2 : x.1 < 2
      · exfalso
        by_cases hx0 : x.1 = 0
        · have hxeq : x = ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ := Fin.ext hx0
          rw [hxeq] at hx
          exact hno.1 hx.symm
        · have hxeq : x = ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hxeq] at hx
          exact hno.2 hx.symm
      · by_cases hxr : x.1 < w.r₀
        · exact Or.inl ⟨hx, by omega, hxr⟩
        · exact Or.inr ⟨hx, by omega⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma not_cross_anchor_c6 {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {a b o₁ o₂ : Fin w.n'}
    (ha : a ∈ S_set w) (hb : b ∈ S_set w) (hab : a ≠ b)
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w)
    (ho12 : w.G'.Adj o₁ o₂) (hao1 : w.G'.Adj a o₁) (hbo2 : w.G'.Adj b o₂)
    (h0a : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ a)
    (h1b : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ b) : False := by
  have hr0 := w.hr₀_ge
  have h0_lt : 0 < w.n' := by have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have ha_b := (mem_S_set.mp ha)
  have hb_b := (mem_S_set.mp hb)
  have ho1_b := (mem_O_set.mp ho₁)
  have ho2_b := (mem_O_set.mp ho₂)
  have h01_adj : w.G'.Adj v0 v1 := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0]; omega))
    (Fin.ne_of_val_ne (by dsimp [v0, v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hab
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (w.G'.ne_of_adj ho12)
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    (Fin.ne_of_val_ne (by dsimp [v1]; omega))
    h0a hao1 ho12 hbo2.symm h1b.symm h01_adj.symm

private lemma not_same_anchor_P3_c6 {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {z a b o₁ o₂ o₃ : Fin w.n'} (hz : z.1 < 2)
    (ha : a ∈ S_set w) (hb : b ∈ S_set w) (hab : a ≠ b)
    (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w)
    (h13 : o₁ ≠ o₃) (h12 : w.G'.Adj o₁ o₂) (h23 : w.G'.Adj o₂ o₃)
    (hza : w.G'.Adj z a) (hzb : w.G'.Adj z b)
    (hao1 : w.G'.Adj a o₁) (hbo3 : w.G'.Adj b o₃) : False := by
  have ha_b := (mem_S_set.mp ha)
  have hb_b := (mem_S_set.mp hb)
  have ho1_b := (mem_O_set.mp ho₁)
  have ho2_b := (mem_O_set.mp ho₂)
  have ho3_b := (mem_O_set.mp ho₃)
  exact c6Free_cycle6 hC6
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hab
    (w.G'.ne_of_adj h12)
    h13
    (Fin.ne_of_val_ne (by omega))
    (w.G'.ne_of_adj h23)
    (Fin.ne_of_val_ne (by omega))
    (Fin.ne_of_val_ne (by omega))
    hza hao1 h12 h23 hbo3.symm hzb.symm

private lemma s11_forces_nbr_singleton {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ o₂ s : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (hadj : w.G'.Adj o₁ o₂)
    (hs1 : s ∈ w.G'.neighborFinset o₁ ∩ S_set w) (hs11 : s ∈ S11_set w) :
    w.G'.neighborFinset o₂ ∩ S_set w = {s} := by
  have hsS : s ∈ S_set w := (Finset.mem_inter.mp hs1).2
  have hso1 : w.G'.Adj s o₁ := ((w.G'.mem_neighborFinset o₁ s).mp (Finset.mem_inter.mp hs1).1).symm
  have hs0 : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s :=
    (Finset.mem_filter.mp hs11).2.1
  have hs1_adj : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ s :=
    (Finset.mem_filter.mp hs11).2.2
  obtain ⟨b₀, hb₀⟩ := O_nbr_S_nonempty w ho₂
  have huniq : ∀ b ∈ w.G'.neighborFinset o₂ ∩ S_set w, b = s := by
    intro b hb
    by_contra hne
    have hbS : b ∈ S_set w := (Finset.mem_inter.mp hb).2
    have hbo2 : w.G'.Adj b o₂ := ((w.G'.mem_neighborFinset o₂ b).mp (Finset.mem_inter.mp hb).1).symm
    have hb2 := (mem_S_set.mp hbS).1
    have hblt := (mem_S_set.mp hbS).2
    rcases w.hR₀_in b hb2 hblt with hb0 | hb1
    · exact not_cross_anchor_c6 w hC6 hbS hsS hne ho₂ ho₁ hadj.symm hbo2 hso1 hb0 hs1_adj
    · exact not_cross_anchor_c6 w hC6 hsS hbS (Ne.symm hne) ho₁ ho₂ hadj hso1 hbo2 hs0 hb1
  have hs_in : s ∈ w.G'.neighborFinset o₂ ∩ S_set w := by
    rw [huniq b₀ hb₀] at hb₀
    exact hb₀
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hs_in, huniq⟩

theorem c6free_O_edge_dichotomy {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ o₂ : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (hadj : w.G'.Adj o₁ o₂) :
    let U := (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w
    U ⊆ S10_set w ∨ U ⊆ S01_set w ∨ ∃ s ∈ S11_set w, U = {s} := by
  intro U
  by_cases h11 : ∃ s ∈ U, s ∈ S11_set w
  · right; right
    rcases h11 with ⟨s, hsU, hs11⟩
    have hsU' : s ∈ w.G'.neighborFinset o₁ ∩ S_set w ∨ s ∈ w.G'.neighborFinset o₂ ∩ S_set w := by
      rcases Finset.mem_inter.mp hsU with ⟨hsN, hsS⟩
      rcases Finset.mem_union.mp hsN with h | h
      · exact Or.inl (Finset.mem_inter.mpr ⟨h, hsS⟩)
      · exact Or.inr (Finset.mem_inter.mpr ⟨h, hsS⟩)
    have hboth : w.G'.neighborFinset o₁ ∩ S_set w = {s} ∧ w.G'.neighborFinset o₂ ∩ S_set w = {s} := by
      rcases hsU' with h | h
      · have h2 := s11_forces_nbr_singleton w hC6 ho₁ ho₂ hadj h hs11
        have hs2 : s ∈ w.G'.neighborFinset o₂ ∩ S_set w := by rw [h2]; simp
        have h1 := s11_forces_nbr_singleton w hC6 ho₂ ho₁ hadj.symm hs2 hs11
        exact ⟨h1, h2⟩
      · have h1 := s11_forces_nbr_singleton w hC6 ho₂ ho₁ hadj.symm h hs11
        have hs1 : s ∈ w.G'.neighborFinset o₁ ∩ S_set w := by rw [h1]; simp
        have h2 := s11_forces_nbr_singleton w hC6 ho₁ ho₂ hadj hs1 hs11
        exact ⟨h1, h2⟩
    refine ⟨s, hs11, ?_⟩
    have hUeq : U = (w.G'.neighborFinset o₁ ∩ S_set w) ∪ (w.G'.neighborFinset o₂ ∩ S_set w) := by
      ext x; simp only [U, Finset.mem_inter, Finset.mem_union]; tauto
    rw [hUeq, hboth.1, hboth.2, Finset.union_self]
  · by_cases h10 : U ⊆ S10_set w
    · exact Or.inl h10
    · by_cases h01 : U ⊆ S01_set w
      · exact Or.inr (Or.inl h01)
      · exfalso
        obtain ⟨a, haU, ha10⟩ := Finset.not_subset.mp h10
        obtain ⟨b, hbU, hb01⟩ := Finset.not_subset.mp h01
        have haS : a ∈ S_set w := (Finset.mem_inter.mp haU).2
        have hbS : b ∈ S_set w := (Finset.mem_inter.mp hbU).2
        have ha01 : a ∈ S01_set w := by
          rcases S_set_mem_partition w haS with h | h | h
          · exact absurd ⟨a, haU, h⟩ h11
          · exact absurd h ha10
          · exact h
        have hb10 : b ∈ S10_set w := by
          rcases S_set_mem_partition w hbS with h | h | h
          · exact absurd ⟨b, hbU, h⟩ h11
          · exact h
          · exact absurd h hb01
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hb10 (h ▸ ha01)
        have ha_adj1 : w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ a :=
          (Finset.mem_filter.mp ha01).2.2
        have hb_adj0 : w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ b :=
          (Finset.mem_filter.mp hb10).2.1
        rcases Finset.mem_union.mp (Finset.mem_inter.mp haU).1 with ha1 | ha2 <;>
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hbU).1 with hb1 | hb2
        · obtain ⟨c, hc⟩ := O_nbr_S_nonempty w ho₂
          have hcU : c ∈ U := Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
          have hcS : c ∈ S_set w := (Finset.mem_inter.mp hc).2
          have hco2 : w.G'.Adj c o₂ := ((w.G'.mem_neighborFinset o₂ c).mp (Finset.mem_inter.mp hc).1).symm
          rcases S_set_mem_partition w hcS with h | hc10 | hc01
          · exact absurd ⟨c, hcU, h⟩ h11
          · have hca : c ≠ a := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hc10 (h ▸ ha01)
            exact not_cross_anchor_c6 w hC6 hcS haS hca ho₂ ho₁ hadj.symm hco2
              ((w.G'.mem_neighborFinset o₁ a).mp ha1).symm (Finset.mem_filter.mp hc10).2.1 ha_adj1
          · have hbc : b ≠ c := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hb10 (h ▸ hc01)
            exact not_cross_anchor_c6 w hC6 hbS hcS hbc ho₁ ho₂ hadj
              ((w.G'.mem_neighborFinset o₁ b).mp hb1).symm hco2 hb_adj0 (Finset.mem_filter.mp hc01).2.2
        · exact not_cross_anchor_c6 w hC6 hbS haS hab.symm ho₂ ho₁ hadj.symm
            ((w.G'.mem_neighborFinset o₂ b).mp hb2).symm
            ((w.G'.mem_neighborFinset o₁ a).mp ha1).symm hb_adj0 ha_adj1
        · exact not_cross_anchor_c6 w hC6 hbS haS hab.symm ho₁ ho₂ hadj
            ((w.G'.mem_neighborFinset o₁ b).mp hb1).symm
            ((w.G'.mem_neighborFinset o₂ a).mp ha2).symm hb_adj0 ha_adj1
        · obtain ⟨c, hc⟩ := O_nbr_S_nonempty w ho₁
          have hcU : c ∈ U := Finset.mem_inter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hc).1, (Finset.mem_inter.mp hc).2⟩
          have hcS : c ∈ S_set w := (Finset.mem_inter.mp hc).2
          have hco1 : w.G'.Adj c o₁ := ((w.G'.mem_neighborFinset o₁ c).mp (Finset.mem_inter.mp hc).1).symm
          rcases S_set_mem_partition w hcS with h | hc10 | hc01
          · exact absurd ⟨c, hcU, h⟩ h11
          · have hca : c ≠ a := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hc10 (h ▸ ha01)
            exact not_cross_anchor_c6 w hC6 hcS haS hca ho₁ ho₂ hadj hco1
              ((w.G'.mem_neighborFinset o₂ a).mp ha2).symm (Finset.mem_filter.mp hc10).2.1 ha_adj1
          · have hbc : b ≠ c := fun h => Finset.disjoint_left.mp (S10_disjoint_S01 w) hb10 (h ▸ hc01)
            exact not_cross_anchor_c6 w hC6 hbS hcS hbc ho₂ ho₁ hadj.symm
              ((w.G'.mem_neighborFinset o₂ b).mp hb2).symm hco1 hb_adj0 (Finset.mem_filter.mp hc01).2.2

theorem c6free_O_P3_unique_nbr {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ o₂ o₃ : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w)
    (hne : o₁ ≠ o₃) (h12 : w.G'.Adj o₁ o₂) (h23 : w.G'.Adj o₂ o₃) :
    ∃ a ∈ S_set w,
      w.G'.neighborFinset o₁ ∩ S_set w = {a} ∧
      w.G'.neighborFinset o₃ ∩ S_set w = {a} := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  obtain ⟨m, hm⟩ := O_nbr_S_nonempty w ho₂
  have hm12 : m ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hm).2⟩
  have hm23 : m ∈ (w.G'.neighborFinset o₂ ∪ w.G'.neighborFinset o₃) ∩ S_set w :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hm).1, (Finset.mem_inter.mp hm).2⟩
  have hE12 := c6free_O_edge_dichotomy w hC6 ho₁ ho₂ h12
  have hE23 := c6free_O_edge_dichotomy w hC6 ho₂ ho₃ h23
  have hz_exists : ∃ z : Fin w.n', z.1 < 2 ∧
      (∀ s ∈ w.G'.neighborFinset o₁ ∩ S_set w, w.G'.Adj z s) ∧
      (∀ s ∈ w.G'.neighborFinset o₃ ∩ S_set w, w.G'.Adj z s) := by
    rcases hE12 with h12_10 | h12_01 | ⟨s₁, hs1_11, hU12⟩ <;>
    rcases hE23 with h23_10 | h23_01 | ⟨s₂, hs2_11, hU23⟩
    · refine ⟨v0, by dsimp [v0]; omega, ?_, ?_⟩
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        exact (Finset.mem_filter.mp (h12_10 hsU)).2.1
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₂ ∪ w.G'.neighborFinset o₃) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        exact (Finset.mem_filter.mp (h23_10 hsU)).2.1
    · exfalso; exact Finset.disjoint_left.mp (S10_disjoint_S01 w) (h12_10 hm12) (h23_01 hm23)
    · exfalso; exact Finset.disjoint_left.mp (S11_disjoint_S10 w)
        (by rw [hU23] at hm23; rw [Finset.mem_singleton.mp hm23]; exact hs2_11) (h12_10 hm12)
    · exfalso; exact Finset.disjoint_left.mp (S10_disjoint_S01 w) (h23_10 hm23) (h12_01 hm12)
    · refine ⟨v1, by dsimp [v1]; omega, ?_, ?_⟩
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        exact (Finset.mem_filter.mp (h12_01 hsU)).2.2
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₂ ∪ w.G'.neighborFinset o₃) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        exact (Finset.mem_filter.mp (h23_01 hsU)).2.2
    · exfalso; exact Finset.disjoint_left.mp (S11_disjoint_S01 w)
        (by rw [hU23] at hm23; rw [Finset.mem_singleton.mp hm23]; exact hs2_11) (h12_01 hm12)
    · exfalso; exact Finset.disjoint_left.mp (S11_disjoint_S10 w)
        (by rw [hU12] at hm12; rw [Finset.mem_singleton.mp hm12]; exact hs1_11) (h23_10 hm23)
    · exfalso; exact Finset.disjoint_left.mp (S11_disjoint_S01 w)
        (by rw [hU12] at hm12; rw [Finset.mem_singleton.mp hm12]; exact hs1_11) (h23_01 hm23)
    · refine ⟨v0, by dsimp [v0]; omega, ?_, ?_⟩
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset o₂) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        rw [hU12, Finset.mem_singleton] at hsU
        rw [hsU]
        exact (Finset.mem_filter.mp hs1_11).2.1
      · intro s hs
        have hsU : s ∈ (w.G'.neighborFinset o₂ ∪ w.G'.neighborFinset o₃) ∩ S_set w :=
          Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hs).1, (Finset.mem_inter.mp hs).2⟩
        rw [hU23, Finset.mem_singleton] at hsU
        rw [hsU]
        exact (Finset.mem_filter.mp hs2_11).2.1
  rcases hz_exists with ⟨z, hz_lt, hz1, hz3⟩
  obtain ⟨a, ha⟩ := O_nbr_S_nonempty w ho₁
  have haS : a ∈ S_set w := (Finset.mem_inter.mp ha).2
  have hao1 : w.G'.Adj a o₁ := ((w.G'.mem_neighborFinset o₁ a).mp (Finset.mem_inter.mp ha).1).symm
  have hza : w.G'.Adj z a := hz1 a ha
  obtain ⟨c, hc⟩ := O_nbr_S_nonempty w ho₃
  have huniq3 : ∀ b ∈ w.G'.neighborFinset o₃ ∩ S_set w, b = a := by
    intro b hb
    by_contra hne_ba
    have hbS : b ∈ S_set w := (Finset.mem_inter.mp hb).2
    have hbo3 : w.G'.Adj b o₃ := ((w.G'.mem_neighborFinset o₃ b).mp (Finset.mem_inter.mp hb).1).symm
    exact not_same_anchor_P3_c6 w hC6 hz_lt haS hbS (Ne.symm hne_ba) ho₁ ho₂ ho₃ hne h12 h23
      hza (hz3 b hb) hao1 hbo3
  have ha3 : a ∈ w.G'.neighborFinset o₃ ∩ S_set w := by
    rw [huniq3 c hc] at hc
    exact hc
  have hao3 : w.G'.Adj a o₃ := ((w.G'.mem_neighborFinset o₃ a).mp (Finset.mem_inter.mp ha3).1).symm
  have huniq1 : ∀ b ∈ w.G'.neighborFinset o₁ ∩ S_set w, b = a := by
    intro b hb
    by_contra hne_ba
    have hbS : b ∈ S_set w := (Finset.mem_inter.mp hb).2
    have hbo1 : w.G'.Adj b o₁ := ((w.G'.mem_neighborFinset o₁ b).mp (Finset.mem_inter.mp hb).1).symm
    exact not_same_anchor_P3_c6 w hC6 hz_lt hbS haS hne_ba ho₁ ho₂ ho₃ hne h12 h23
      (hz1 b hb) hza hbo1 hao3
  exact ⟨a, haS,
    Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, huniq1⟩,
    Finset.eq_singleton_iff_unique_mem.mpr ⟨ha3, huniq3⟩⟩

private lemma E1_common_anchor_of_distinct_nbrs {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    {o₁ u₁ a b : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (hu₁ : u₁ ∈ O_set w) (h1u : w.G'.Adj o₁ u₁)
    (hab : a ≠ b) (ha1 : w.G'.neighborFinset o₁ ∩ S_set w = {a})
    (hb1 : w.G'.neighborFinset u₁ ∩ S_set w = {b}) :
    ∃ z : Fin w.n', z.1 < 2 ∧ w.G'.Adj z a ∧ w.G'.Adj z b := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have ha_mem : a ∈ w.G'.neighborFinset o₁ ∩ S_set w := by rw [ha1]; simp
  have hb_mem : b ∈ w.G'.neighborFinset u₁ ∩ S_set w := by rw [hb1]; simp
  have haU : a ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset u₁) ∩ S_set w :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp ha_mem).1, (Finset.mem_inter.mp ha_mem).2⟩
  have hbU : b ∈ (w.G'.neighborFinset o₁ ∪ w.G'.neighborFinset u₁) ∩ S_set w :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hb_mem).1, (Finset.mem_inter.mp hb_mem).2⟩
  rcases c6free_O_edge_dichotomy w hC6 ho₁ hu₁ h1u with h10 | h01 | ⟨s, _, hUs⟩
  · exact ⟨v0, by dsimp [v0]; omega, (Finset.mem_filter.mp (h10 haU)).2.1, (Finset.mem_filter.mp (h10 hbU)).2.1⟩
  · exact ⟨v1, by dsimp [v1]; omega, (Finset.mem_filter.mp (h01 haU)).2.2, (Finset.mem_filter.mp (h01 hbU)).2.2⟩
  · exfalso
    rw [hUs, Finset.mem_singleton] at haU hbU
    exact hab (haU.trans hbU.symm)

theorem no_P3_in_O_of_c6Free {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    (hr₀ : Δ + 3 ≤ w.r₀)
    {o₁ o₂ o₃ : Fin w.n'} (ho₁ : o₁ ∈ O_set w) (ho₂ : o₂ ∈ O_set w) (ho₃ : o₃ ∈ O_set w)
    (hne : o₁ ≠ o₃) (h12 : w.G'.Adj o₁ o₂) (h23 : w.G'.Adj o₂ o₃) : False := by
  have hr₀_le := w.hr₀_le_two_Δ
  obtain ⟨a, haS, ha1, _⟩ := c6free_O_P3_unique_nbr w hC6 ho₁ ho₂ ho₃ hne h12 h23
  have ho₁_ge : w.r₀ ≤ o₁.1 := mem_O_set.mp ho₁
  obtain ⟨s₀, hs₀2, hs₀lt, hs₀o₁_C⟩ := w.houtside_to_S o₁ ho₁_ge
  have hs₀_in : s₀ ∈ w.G'.neighborFinset o₁ ∩ S_set w := Finset.mem_inter.mpr
    ⟨(w.G'.mem_neighborFinset o₁ s₀).mpr ((w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ hs₀o₁_C)).symm,
     mem_S_set.mpr ⟨hs₀2, hs₀lt⟩⟩
  rw [ha1, Finset.mem_singleton] at hs₀_in
  have hao₁_C : s(a, o₁) ∈ w.C' := hs₀_in ▸ hs₀o₁_C
  let D := w.G'.neighborFinset o₁ ∩ O_set w
  have hdeg_o1 : w.G'.degree o₁ = 1 + D.card := by
    rw [deg_O_split w ho₁, ha1, Finset.card_singleton]
  have hmin_o1 := reduced_min_degree w o₁
  have hD_ge2 : 1 < D.card := by omega
  obtain ⟨u₁, hu₁D, u₂, hu₂D, hu12⟩ := Finset.one_lt_card.mp hD_ge2
  have hu₁O : u₁ ∈ O_set w := (Finset.mem_inter.mp hu₁D).2
  have hu₂O : u₂ ∈ O_set w := (Finset.mem_inter.mp hu₂D).2
  have ho1u1 : w.G'.Adj o₁ u₁ := (w.G'.mem_neighborFinset o₁ u₁).mp (Finset.mem_inter.mp hu₁D).1
  have ho1u2 : w.G'.Adj o₁ u₂ := (w.G'.mem_neighborFinset o₁ u₂).mp (Finset.mem_inter.mp hu₂D).1
  obtain ⟨b, hbS, hbu1, hbu2⟩ :=
    c6free_O_P3_unique_nbr w hC6 hu₁O ho₁ hu₂O hu12 ho1u1.symm ho1u2
  have hDu_nbr : ∀ u ∈ D, w.G'.neighborFinset u ∩ S_set w = {b} := by
    intro u huD
    by_cases hu : u = u₁
    · exact hu ▸ hbu1
    · have huO : u ∈ O_set w := (Finset.mem_inter.mp huD).2
      have ho1u : w.G'.Adj o₁ u := (w.G'.mem_neighborFinset o₁ u).mp (Finset.mem_inter.mp huD).1
      obtain ⟨b', _, hbu, hbu1'⟩ :=
        c6free_O_P3_unique_nbr w hC6 huO ho₁ hu₁O hu ho1u.symm ho1u1
      have hbb' : b' = b := by
        have hmem : b' ∈ ({b} : Finset (Fin w.n')) := by rw [← hbu1, hbu1']; simp
        exact Finset.mem_singleton.mp hmem
      exact hbb' ▸ hbu
  by_cases hba : b = a
  · subst hba
    have hD_sub : D ⊆ w.G'.neighborFinset b ∩ w.G'.neighborFinset o₁ := by
      intro u huD
      have hNu : w.G'.neighborFinset u ∩ S_set w = {b} := hDu_nbr u huD
      have hb_in : b ∈ w.G'.neighborFinset u ∩ S_set w := by rw [hNu]; simp
      have hbu_adj : w.G'.Adj b u := ((w.G'.mem_neighborFinset u b).mp (Finset.mem_inter.mp hb_in).1).symm
      exact Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset b u).mpr hbu_adj, (Finset.mem_inter.mp huD).1⟩
    have hD_le := Finset.card_le_card hD_sub
    have hdef := reduced_defect_inequality w hao₁_C
    have hdeg_b := w.hmaxDeg b
    have hdeg_o1_le := w.hmaxDeg o₁
    omega
  · obtain ⟨z, hz_lt, hza, hzb⟩ :=
      E1_common_anchor_of_distinct_nbrs w hC6 ho₁ hu₁O ho1u1 (Ne.symm hba) ha1 hbu1
    have ha_b := (mem_S_set.mp haS)
    have hb_b := (mem_S_set.mp hbS)
    have hu1_b := (mem_O_set.mp hu₁O)
    have hu2_b := (mem_O_set.mp hu₂O)
    have hao1_adj : w.G'.Adj a o₁ := by
      have hm : a ∈ w.G'.neighborFinset o₁ ∩ S_set w := by rw [ha1]; simp
      exact ((w.G'.mem_neighborFinset o₁ a).mp (Finset.mem_inter.mp hm).1).symm
    have hbu1_adj : w.G'.Adj b u₁ := by
      have hm : b ∈ w.G'.neighborFinset u₁ ∩ S_set w := by rw [hbu1]; simp
      exact ((w.G'.mem_neighborFinset u₁ b).mp (Finset.mem_inter.mp hm).1).symm
    have hbu2_adj : w.G'.Adj b u₂ := by
      have hm : b ∈ w.G'.neighborFinset u₂ ∩ S_set w := by rw [hbu2]; simp
      exact ((w.G'.mem_neighborFinset u₂ b).mp (Finset.mem_inter.mp hm).1).symm
    by_cases hu12_adj : w.G'.Adj u₁ u₂
    · exact c6Free_cycle6 hC6
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Ne.symm hba)
        (w.G'.ne_of_adj ho1u1)
        (w.G'.ne_of_adj ho1u2)
        (Fin.ne_of_val_ne (by omega))
        hu12
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        hza hao1_adj ho1u1 hu12_adj hbu2_adj.symm hzb.symm
    · have hdeg_u2 : w.G'.degree u₂ = 1 + (w.G'.neighborFinset u₂ ∩ O_set w).card := by
        rw [deg_O_split w hu₂O, hbu2, Finset.card_singleton]
      have hmin_u2 := reduced_min_degree w u₂
      have ho1_u2 : o₁ ∈ w.G'.neighborFinset u₂ ∩ O_set w :=
        Finset.mem_inter.mpr ⟨(w.G'.mem_neighborFinset u₂ o₁).mpr ho1u2.symm, ho₁⟩
      have her_pos : 0 < ((w.G'.neighborFinset u₂ ∩ O_set w).erase o₁).card := by
        have her := Finset.card_erase_add_one ho1_u2
        omega
      obtain ⟨w', hw'_er⟩ := Finset.card_pos.mp her_pos
      have hw'_ne_o1 : w' ≠ o₁ := (Finset.mem_erase.mp hw'_er).1
      have hw'_mem := (Finset.mem_erase.mp hw'_er).2
      have hw'O : w' ∈ O_set w := (Finset.mem_inter.mp hw'_mem).2
      have hw'_b := (mem_O_set.mp hw'O)
      have hu2w' : w.G'.Adj u₂ w' := (w.G'.mem_neighborFinset u₂ w').mp (Finset.mem_inter.mp hw'_mem).1
      have hw'_ne_u1 : w' ≠ u₁ := by
        intro h; subst h; exact hu12_adj hu2w'.symm
      obtain ⟨c, _, ha1', hcw'⟩ :=
        c6free_O_P3_unique_nbr w hC6 ho₁ hu₂O hw'O hw'_ne_o1.symm ho1u2 hu2w'
      have hca : c = a := by
        have hm : c ∈ ({a} : Finset (Fin w.n')) := by rw [← ha1, ha1']; simp
        exact Finset.mem_singleton.mp hm
      have haw' : w.G'.Adj w' a := by
        have hm : a ∈ w.G'.neighborFinset w' ∩ S_set w := by rw [hcw', hca]; simp
        exact (w.G'.mem_neighborFinset w' a).mp (Finset.mem_inter.mp hm).1
      exact c6Free_cycle6 hC6
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (Ne.symm hba)
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (w.G'.ne_of_adj ho1u1)
        (Fin.ne_of_val_ne (by omega))
        (w.G'.ne_of_adj ho1u2)
        hw'_ne_o1.symm
        (Fin.ne_of_val_ne (by omega))
        hu12
        hw'_ne_u1.symm
        (Fin.ne_of_val_ne (by omega))
        (Fin.ne_of_val_ne (by omega))
        (w.G'.ne_of_adj hu2w')
        hao1_adj ho1u1 hbu1_adj.symm hbu2_adj hu2w' haw'

theorem c6free_deg_O_le_one {Δ T : ℕ} (w : ReducedWitness Δ T) (hC6 : C6Free w.G')
    (hr₀ : Δ + 3 ≤ w.r₀) {o : Fin w.n'} (ho : o ∈ O_set w) :
    (w.G'.neighborFinset o ∩ O_set w).card ≤ 1 := by
  by_contra hgt
  have h1 : 1 < (w.G'.neighborFinset o ∩ O_set w).card := by omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp h1
  exact no_P3_in_O_of_c6Free w hC6 hr₀
    (Finset.mem_inter.mp hu₁).2 ho (Finset.mem_inter.mp hu₂).2 hne
    ((w.G'.mem_neighborFinset o u₁).mp (Finset.mem_inter.mp hu₁).1).symm
    ((w.G'.mem_neighborFinset o u₂).mp (Finset.mem_inter.mp hu₂).1)

end

end D6
