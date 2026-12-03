module

public import D6.ProfileSortD6_Defs
public import D6.Core.SortedWitness

/-!
# D6.ProfileSortD6_Stage1

Invariant-preserving Stage-1 sort (`sort_stage1_inv`), partitioning `S` into
`S11 | S10 | S01` with `SB1` and preserving `k11`, anchor degrees, and any
permutation-invariant graph predicate.
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

private lemma antitone_ge_prefix {m : ℕ} {f : Fin m → ℕ}
    (hf : ∀ i j : Fin m, i ≤ j → f j ≤ f i) (c : ℕ) :
    let cnt := (Finset.univ.filter fun i : Fin m => c ≤ f i).card
    ∀ i : Fin m, i.1 < cnt ↔ c ≤ f i := by
  intro cnt i
  let S : Finset (Fin m) := Finset.univ.filter fun j => c ≤ f j
  change i.1 < S.card ↔ c ≤ f i
  constructor
  · intro hlt
    by_contra hno
    have hsub : S ⊆ Finset.univ.filter fun j : Fin m => j.1 < i.1 := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hfj : c ≤ f j := (Finset.mem_filter.mp hj).2
      by_contra hji
      have hle : i ≤ j := Fin.le_def.mpr (by omega)
      have := hf i j hle
      omega
    have hcard : (Finset.univ.filter fun j : Fin m => j.1 < i.1).card = i.1 := by
      conv_rhs => rw [← Fintype.card_fin i.1, ← Finset.card_univ]
      refine Finset.card_bij (fun (j : Fin m) (hj : j ∈ Finset.univ.filter fun j : Fin m => j.1 < i.1) =>
          (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin i.1)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
    have := Finset.card_le_card hsub
    omega
  · intro hci
    have hsub : Finset.univ.filter (fun j : Fin m => j.1 ≤ i.1) ⊆ S := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hji : j ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
      exact Nat.le_trans hci (hf j i hji)
    have hcard : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1).card = i.1 + 1 := by
      conv_rhs => rw [← Fintype.card_fin (i.1 + 1), ← Finset.card_univ]
      refine Finset.card_bij (fun (j : Fin m) (hj : j ∈ Finset.univ.filter fun j : Fin m => j.1 ≤ i.1) =>
          (⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
    have := Finset.card_le_card hsub
    omega

theorem sort_stage1_inv {Δ T : ℕ} (w : ReducedWitness Δ T)
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP : ∀ e : Equiv.Perm (Fin w.n'), P w.G' → P (w.G'.comap e))
    (hwP : P w.G') :
    ∃ w₁ : ProfileStage1Witness Δ T,
      w₁.n' = w.n' ∧ w₁.r₀ = w.r₀ ∧
      w₁.k11 = k11_count w ∧
      w₁.G'.degree ⟨0, by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega⟩ =
        w.G'.degree ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∧
      w₁.G'.degree ⟨1, by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega⟩ =
        w.G'.degree ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∧
      P w₁.G' := by
  have h0_lt : 0 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  have h1_lt : 1 < w.n' := by have := w.hr₀_ge; have := w.hr₀_le_n'; omega
  let keyS : Fin (w.r₀ - 2) → ℕ := fun i =>
    (if w.G'.Adj ⟨0, h0_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ then 2 else 0) +
    (if w.G'.Adj ⟨1, h1_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ then 1 else 0)
  obtain ⟨πS, hπS⟩ := exists_perm_antitone (fun a b : ℕ => a ≤ b) Nat.le_total
    (fun _ _ _ => Nat.le_trans) keyS
  let eS : Equiv.Perm (Fin w.n') := liftBlockPerm w.hr₀_ge w.hr₀_le_n' πS (Equiv.refl _)
  have heS0 : eS ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := liftBlockPerm_lt2 (by dsimp; omega)
  have heS1 : eS ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := liftBlockPerm_lt2 (by dsimp; omega)
  have heSR : ∀ v : Fin w.n', (eS v).1 < w.r₀ ↔ v.1 < w.r₀ :=
    liftBlockPerm_lt_r0_iff w.hr₀_ge w.hr₀_le_n' πS (Equiv.refl _)
  let w_tr : ReducedWitness Δ T := transportWitness w eS heS0 heS1 heSR
  have hw1n : w_tr.n' = w.n' := rfl
  have hw1r : w_tr.r₀ = w.r₀ := rfl
  have hkeyS_eq : ∀ i : Fin (w.r₀ - 2),
      keyS (πS i) =
        (if w_tr.G'.Adj ⟨0, h0_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ then 2 else 0) +
        (if w_tr.G'.Adj ⟨1, h1_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ then 1 else 0) := by
    intro i
    have he_i : eS ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ =
        ⟨2 + (πS i).1, by have := (πS i).2; have := w.hr₀_le_n'; omega⟩ :=
      liftBlockPerm_S (hr₀_ge := w.hr₀_ge) (hr₀_le := w.hr₀_le_n')
        (σS := πS) (σO := Equiv.refl _) i.2
    change _ =
      (if w.G'.Adj (eS ⟨0, h0_lt⟩) (eS ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩) then 2 else 0) +
      (if w.G'.Adj (eS ⟨1, h1_lt⟩) (eS ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩) then 1 else 0)
    rw [heS0, heS1, he_i]
  let k11 := (Finset.univ.filter fun i : Fin (w.r₀ - 2) => 3 ≤ keyS (πS i)).card
  let k12 := (Finset.univ.filter fun i : Fin (w.r₀ - 2) => 2 ≤ keyS (πS i)).card
  let k10 := k12 - k11
  let k01 := (w.r₀ - 2) - k12
  have hk11_le : k11 ≤ k12 := Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  have hk12_le : k12 ≤ w.r₀ - 2 := by
    calc k12 ≤ (Finset.univ : Finset (Fin (w.r₀ - 2))).card := Finset.card_filter_le _ _
      _ = w.r₀ - 2 := by simp
  have hge3 := antitone_ge_prefix hπS 3
  have hge2 := antitone_ge_prefix hπS 2
  have hk11_adj1 : ∀ i : Fin (w.r₀ - 2), i.1 < k11 ↔
      w_tr.G'.Adj ⟨0, h0_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ ∧
      w_tr.G'.Adj ⟨1, h1_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ := by
    intro i; have h := hge3 i; change i.1 < k11 ↔ 3 ≤ keyS (πS i) at h; rw [h, hkeyS_eq i]; split_ifs <;> simp_all
  have hk12_adj1 : ∀ i : Fin (w.r₀ - 2), i.1 < k12 ↔
      w_tr.G'.Adj ⟨0, h0_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ := by
    intro i; have h := hge2 i; change i.1 < k12 ↔ 2 ≤ keyS (πS i) at h; rw [h, hkeyS_eq i]; split_ifs <;> simp_all
  have hk_deg0 : k11 + k10 ≤ Δ - 1 := by
    have hsub : (Finset.univ.filter fun i : Fin (w.r₀ - 2) => i.1 < k12).image
        (fun i : Fin (w.r₀ - 2) => (⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n')) ⊆
        (w_tr.G'.neighborFinset ⟨0, h0_lt⟩).erase ⟨1, h1_lt⟩ := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
      exact (w_tr.G'.mem_neighborFinset _ _).mpr ((hk12_adj1 i).mp (Finset.mem_filter.mp hi).2)
    have h1_mem : (⟨1, h1_lt⟩ : Fin w_tr.n') ∈ w_tr.G'.neighborFinset ⟨0, h0_lt⟩ :=
      (w_tr.G'.mem_neighborFinset _ _).mpr ((w_tr.G'.mem_edgeSet).mp (w_tr.hclique.subset_edges _ w_tr.hseed_mem))
    have her := Finset.card_erase_add_one h1_mem
    have hdeg := w_tr.hmaxDeg ⟨0, h0_lt⟩
    rw [← w_tr.G'.card_neighborFinset_eq_degree] at hdeg
    have hinj : Function.Injective (fun i : Fin (w.r₀ - 2) =>
        (⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n')) := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have himg := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at himg
    have hcf : (Finset.univ.filter fun i : Fin (w.r₀ - 2) => i.1 < k12).card = k12 := by
      conv_rhs => rw [← Fintype.card_fin k12, ← Finset.card_univ]
      refine Finset.card_bij (fun (i : Fin (w.r₀ - 2)) hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
    omega
  have hk_deg1 : k11 + k01 ≤ Δ - 1 := by
    have hsub : (Finset.univ.filter fun i : Fin (w.r₀ - 2) => i.1 < k11 ∨ k12 ≤ i.1).image
        (fun i : Fin (w.r₀ - 2) => (⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n')) ⊆
        (w_tr.G'.neighborFinset ⟨1, h1_lt⟩).erase ⟨0, h0_lt⟩ := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
      rw [w_tr.G'.mem_neighborFinset]
      change w_tr.G'.Adj ⟨1, h1_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩
      rcases (Finset.mem_filter.mp hi).2 with h1 | h2
      · exact ((hk11_adj1 i).mp h1).2
      · have hno0 : ¬ w_tr.G'.Adj ⟨0, h0_lt⟩ ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ :=
          fun h => by have := (hk12_adj1 i).mpr h; omega
        rcases w_tr.hR₀_in ⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩
            (by dsimp; omega) (by dsimp; have := i.2; omega) with h0 | h1
        · exact absurd h0 hno0
        · exact h1
    have h0_mem : (⟨0, h0_lt⟩ : Fin w_tr.n') ∈ w_tr.G'.neighborFinset ⟨1, h1_lt⟩ :=
      (w_tr.G'.mem_neighborFinset _ _).mpr ((w_tr.G'.mem_edgeSet).mp (w_tr.hclique.subset_edges _ w_tr.hseed_mem)).symm
    have her := Finset.card_erase_add_one h0_mem
    have hdeg := w_tr.hmaxDeg ⟨1, h1_lt⟩
    rw [← w_tr.G'.card_neighborFinset_eq_degree] at hdeg
    have hinj : Function.Injective (fun i : Fin (w.r₀ - 2) =>
        (⟨2 + i.1, by have := i.2; have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n')) := fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have himg := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at himg
    have hcf : (Finset.univ.filter fun i : Fin (w.r₀ - 2) => i.1 < k11 ∨ k12 ≤ i.1).card = k11 + k01 := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (w.r₀ - 2) => i.1 < k11)
          (Finset.univ.filter fun i : Fin (w.r₀ - 2) => k12 ≤ i.1) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2; omega
      have hu : (Finset.univ.filter fun i : Fin (w.r₀ - 2) => i.1 < k11 ∨ k12 ≤ i.1) =
          (Finset.univ.filter fun i : Fin (w.r₀ - 2) => i.1 < k11) ∪
          (Finset.univ.filter fun i : Fin (w.r₀ - 2) => k12 ≤ i.1) := by
        ext i; simp [Finset.mem_filter, Finset.mem_union]
      rw [hu, Finset.card_union_of_disjoint hdisj]
      have c1 : (Finset.univ.filter fun i : Fin (w.r₀ - 2) => i.1 < k11).card = k11 := by
        conv_rhs => rw [← Fintype.card_fin k11, ← Finset.card_univ]
        refine Finset.card_bij (fun (i : Fin (w.r₀ - 2)) hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
        · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩
      have c2 : (Finset.univ.filter fun i : Fin (w.r₀ - 2) => k12 ≤ i.1).card = k01 := by
        conv_rhs => rw [← Fintype.card_fin k01, ← Finset.card_univ]
        refine Finset.card_bij (fun (i : Fin (w.r₀ - 2)) hi =>
            ⟨i.1 - k12, by have := (Finset.mem_filter.mp hi).2; have := i.2; omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by have hv := Fin.mk.inj h; omega)
        · intro j _
          exact ⟨⟨k12 + j.1, by have := j.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩
      rw [c1, c2]
    omega
  let w₁ : ProfileStage1Witness Δ T := {
    toReducedWitness := w_tr
    k11 := k11
    k10 := k10
    k01 := k01
    hk_sum := by rw [hw1r]; omega
    hk_deg0 := hk_deg0
    hk_deg1 := hk_deg1
    hk11_adj := fun i hi => (hk11_adj1 ⟨i, by omega⟩).mp hi
    hk10_adj := fun i hi => by
      have hlt : k11 + i < w.r₀ - 2 := by omega
      have h0 := (hk12_adj1 ⟨k11 + i, hlt⟩).mp (by dsimp; omega)
      have heq : (⟨2 + (k11 + i), by have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n') =
          ⟨2 + k11 + i, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
      have h1 : ¬ w_tr.G'.Adj ⟨1, h1_lt⟩ ⟨2 + k11 + i, by have := w.hr₀_le_n'; omega⟩ := by
        intro ha
        have ha' : w_tr.G'.Adj ⟨1, h1_lt⟩ ⟨2 + (k11 + i), by have := w.hr₀_le_n'; omega⟩ :=
          heq ▸ ha
        have : k11 + i < k11 := (hk11_adj1 ⟨k11 + i, hlt⟩).mpr ⟨h0, ha'⟩
        omega
      exact ⟨heq ▸ h0, h1⟩
    hk01_adj := fun i hi => by
      have hlt : k11 + k10 + i < w.r₀ - 2 := by omega
      have hno0 : ¬ w_tr.G'.Adj ⟨0, h0_lt⟩ ⟨2 + k11 + k10 + i, by have := w.hr₀_le_n'; omega⟩ := by
        intro ha
        have heq : (⟨2 + (k11 + k10 + i), by have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n') =
            ⟨2 + k11 + k10 + i, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
        have : k11 + k10 + i < k12 := (hk12_adj1 ⟨k11 + k10 + i, hlt⟩).mpr (heq ▸ ha)
        omega
      rcases w_tr.hR₀_in ⟨2 + k11 + k10 + i, by have := w.hr₀_le_n'; omega⟩
          (by dsimp; omega) (by dsimp; omega) with h0 | h1
      · exact absurd h0 hno0
      · exact ⟨hno0, h1⟩
    hsorted_S := fun s hs => by
      rw [hw1r] at hs
      have hlt1 : s + 1 < w.r₀ - 2 := hs
      have hlt0 : s < w.r₀ - 2 := by omega
      refine ⟨fun hadj => ?_, fun h0s h0s1 h1s1 => ?_⟩
      · have h0 := (hk12_adj1 ⟨s + 1, hlt1⟩).mpr hadj
        exact (hk12_adj1 ⟨s, hlt0⟩).mp (by dsimp at h0 ⊢; omega)
      · have h11 := (hk11_adj1 ⟨s + 1, hlt1⟩).mpr ⟨h0s1, h1s1⟩
        exact ((hk11_adj1 ⟨s, hlt0⟩).mp (by dsimp at h11 ⊢; omega)).2
  }
  have hk11_pres : k11_count w_tr = k11_count w := by
    unfold k11_count
    change ((w.G'.comap eS).neighborFinset ⟨0, h0_lt⟩ ∩ (w.G'.comap eS).neighborFinset ⟨1, h1_lt⟩).card =
      (w.G'.neighborFinset ⟨0, h0_lt⟩ ∩ w.G'.neighborFinset ⟨1, h1_lt⟩).card
    refine Finset.card_bij (fun x _ => eS x) ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx0, hx1⟩
      rw [SimpleGraph.mem_neighborFinset] at hx0 hx1
      change w.G'.Adj (eS ⟨0, h0_lt⟩) (eS x) at hx0
      change w.G'.Adj (eS ⟨1, h1_lt⟩) (eS x) at hx1
      rw [heS0] at hx0
      rw [heS1] at hx1
      exact Finset.mem_inter.mpr
        ⟨(w.G'.mem_neighborFinset ⟨0, h0_lt⟩ (eS x)).mpr hx0,
         (w.G'.mem_neighborFinset ⟨1, h1_lt⟩ (eS x)).mpr hx1⟩
    · intro x₁ _ x₂ _ h
      exact eS.injective h
    · intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hy0, hy1⟩
      rw [SimpleGraph.mem_neighborFinset] at hy0 hy1
      refine ⟨eS.symm y, Finset.mem_inter.mpr ⟨?_, ?_⟩, eS.apply_symm_apply y⟩
      · rw [SimpleGraph.mem_neighborFinset]
        change w.G'.Adj (eS ⟨0, h0_lt⟩) (eS (eS.symm y))
        rw [heS0, eS.apply_symm_apply]
        exact hy0
      · rw [SimpleGraph.mem_neighborFinset]
        change w.G'.Adj (eS ⟨1, h1_lt⟩) (eS (eS.symm y))
        rw [heS1, eS.apply_symm_apply]
        exact hy1
  have hdeg0_pres : w₁.G'.degree ⟨0, h0_lt⟩ = w.G'.degree ⟨0, h0_lt⟩ := by
    change (w.G'.comap eS).degree ⟨0, h0_lt⟩ = w.G'.degree ⟨0, h0_lt⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => eS x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      change w.G'.Adj (eS ⟨0, h0_lt⟩) (eS x) at hx
      rw [heS0] at hx
      exact hx
    · intro _ _ _ _ h
      exact eS.injective h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      refine ⟨eS.symm y, ?_, eS.apply_symm_apply y⟩
      rw [SimpleGraph.mem_neighborFinset]
      change w.G'.Adj (eS ⟨0, h0_lt⟩) (eS (eS.symm y))
      rw [heS0, eS.apply_symm_apply]
      exact hy
  have hdeg1_pres : w₁.G'.degree ⟨1, h1_lt⟩ = w.G'.degree ⟨1, h1_lt⟩ := by
    change (w.G'.comap eS).degree ⟨1, h1_lt⟩ = w.G'.degree ⟨1, h1_lt⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ => eS x) ?_ ?_ ?_
    · intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      change w.G'.Adj (eS ⟨1, h1_lt⟩) (eS x) at hx
      rw [heS1] at hx
      exact hx
    · intro _ _ _ _ h
      exact eS.injective h
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      refine ⟨eS.symm y, ?_, eS.apply_symm_apply y⟩
      rw [SimpleGraph.mem_neighborFinset]
      change w.G'.Adj (eS ⟨1, h1_lt⟩) (eS (eS.symm y))
      rw [heS1, eS.apply_symm_apply]
      exact hy
  refine ⟨w₁, rfl, rfl, ?_, hdeg0_pres, hdeg1_pres, hP eS hwP⟩
  exact w₁.k11_eq_k11_count.trans hk11_pres

end

end D6
