/-
  `ProfileSortD5.lean`: Corrected `(c1)` anchor-profile enumerations (`profiles5`, `profiles5Ordered`),
  `mem_profiles5_iff`, invariant-preserving `sort_stage1_inv` (`SB1`) and `sort_stage3_inv` (`SB2`),
  and end-to-end `Δ = 5, T = 16, C6Free` witness-sorting pipelines plugging directly into
  `Soundness.sorted_witness_sat_cnfGen_base`.
-/

import BoundsD5
import OPathFreeD5
import Swap01D5
import Soundness

namespace Erdos149

open scoped Classical
open SimpleGraph

/-! ### 1. Anchor Profiles for `Δ = 5` (`profiles5Ordered` & `profiles5`) -/

/-- All ordered feasible anchor profiles `(k11, k10, k01)` for `Δ = 5` at `r0`
    (counts `10, 15, 10, 6, 3, 1` for `r0 = 5..10`). -/
def profiles5Ordered (r0 : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (r0 - 1)).flatMap fun k11 =>
    (List.range (r0 - 1 - k11)).filterMap fun k10 =>
      let k01 := r0 - 2 - k11 - k10
      if k11 + k10 ≤ 4 ∧ k11 + k01 ≤ 4 then some (k11, k10, k01) else none

/-- Corrected `(c1)` unordered (`k10 ≥ k01`) anchor profiles `(k11, k10, k01)` for `Δ = 5` at `r0`
    (exact counts `6, 9, 6, 4, 2, 1` for `r0 = 5..10`, matching `D5_NEXT_PLAN.md §1.2`). -/
def profiles5 (r0 : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (r0 - 1)).flatMap fun k11 =>
    (List.range (r0 - 1 - k11)).filterMap fun k10 =>
      let k01 := r0 - 2 - k11 - k10
      if k11 + k10 ≤ 4 ∧ k11 + k01 ≤ 4 ∧ k01 ≤ k10 then some (k11, k10, k01) else none

theorem profiles5_lengths :
    (profiles5 5).length = 6 ∧ (profiles5 6).length = 9 ∧
    (profiles5 7).length = 6 ∧ (profiles5 8).length = 4 ∧
    (profiles5 9).length = 2 ∧ (profiles5 10).length = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem profiles5Ordered_lengths :
    (profiles5Ordered 5).length = 10 ∧ (profiles5Ordered 6).length = 15 ∧
    (profiles5Ordered 7).length = 10 ∧ (profiles5Ordered 8).length = 6 ∧
    (profiles5Ordered 9).length = 3 ∧ (profiles5Ordered 10).length = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem profiles5_r10_eq : profiles5 10 = [(0, 4, 4)] := rfl

theorem mem_profiles5Ordered_iff {r0 k11 k10 k01 : ℕ} (hr0 : 2 ≤ r0) :
    (k11, k10, k01) ∈ profiles5Ordered r0 ↔
      k11 + k10 + k01 = r0 - 2 ∧ k11 + k10 ≤ 4 ∧ k11 + k01 ≤ 4 := by
  unfold profiles5Ordered
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨h1, h2⟩, rfl, rfl, rfl⟩
    omega
  · rintro ⟨hsum, h1, h2⟩
    refine ⟨k11, by omega, k10, by omega, ⟨h1, by omega⟩, rfl, rfl, by omega⟩

theorem mem_profiles5_iff {r0 k11 k10 k01 : ℕ} (hr0 : 2 ≤ r0) :
    (k11, k10, k01) ∈ profiles5 r0 ↔
      k11 + k10 + k01 = r0 - 2 ∧ k11 + k10 ≤ 4 ∧ k11 + k01 ≤ 4 ∧ k01 ≤ k10 := by
  unfold profiles5
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩
    omega
  · rintro ⟨hsum, h1, h2, h3⟩
    refine ⟨k11, by omega, k10, by omega, ⟨h1, by omega, by omega⟩, rfl, rfl, by omega⟩

/-! ### 2. `ProfileStage1Witness`, `ProfileSortedWitness`, and Degree/`k11` Identities -/

/-- Stage-1 sorted `ReducedWitness` carrying exact anchor profile blocks
    `S11 = [2, 2+k11)`, `S10 = [2+k11, 2+k11+k10)`, `S01 = [2+k11+k10, r₀)` and `SB1`. -/
structure ProfileStage1Witness (Δ T : ℕ) extends ReducedWitness Δ T where
  k11 : ℕ
  k10 : ℕ
  k01 : ℕ
  hk_sum : k11 + k10 + k01 = r₀ - 2
  hk_deg0 : k11 + k10 ≤ Δ - 1
  hk_deg1 : k11 + k01 ≤ Δ - 1
  hk11_adj : ∀ i : ℕ, (hi : i < k11) →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hk10_adj : ∀ i : ℕ, (hi : i < k10) →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    ¬ G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hk01_adj : ∀ i : ℕ, (hi : i < k01) →
    ¬ G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + k10 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + k10 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hSB1_0 : ∀ s : ℕ, (hs : 3 + s < r₀) →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨3 + s, by have := hr₀_le_n'; omega⟩ →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨2 + s, by have := hr₀_le_n'; omega⟩
  hSB1_1 : ∀ s : ℕ, (hs : 3 + s < r₀) →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨2 + s, by have := hr₀_le_n'; omega⟩ →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨3 + s, by have := hr₀_le_n'; omega⟩ →
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨3 + s, by have := hr₀_le_n'; omega⟩ →
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩ ⟨2 + s, by have := hr₀_le_n'; omega⟩

/-- Full `SB1 + SB2` sorted witness extending `Soundness.SortedWitness Δ T` with exact
    anchor profile `(k11, k10, k01)` — plugs directly into `sorted_witness_sat_cnfGen_base`. -/
structure ProfileSortedWitness (Δ T : ℕ) extends SortedWitness Δ T where
  k11 : ℕ
  k10 : ℕ
  k01 : ℕ
  hk_sum : k11 + k10 + k01 = r₀ - 2
  hk_deg0 : k11 + k10 ≤ Δ - 1
  hk_deg1 : k11 + k01 ≤ Δ - 1
  hk11_adj : ∀ i : ℕ, (hi : i < k11) →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hk10_adj : ∀ i : ℕ, (hi : i < k10) →
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    ¬ G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hk01_adj : ∀ i : ℕ, (hi : i < k01) →
    ¬ G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + k10 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + k10 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩

private lemma profile_deg_k11_eq {Δ T : ℕ} (w : ReducedWitness Δ T)
    (k11 k10 k01 : ℕ) (hk_sum : k11 + k10 + k01 = w.r₀ - 2)
    (hk11_adj : ∀ i : ℕ, (hi : i < k11) →
      w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∧
      w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (hk10_adj : ∀ i : ℕ, (hi : i < k10) →
      w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + k11 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∧
      ¬ w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + k11 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (hk01_adj : ∀ i : ℕ, (hi : i < k01) →
      ¬ w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + k11 + k10 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∧
      w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + k11 + k10 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩) :
    w.G'.degree ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ = 1 + k11 + k10 ∧
    w.G'.degree ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ = 1 + k11 + k01 ∧
    k11 = k11_count w := by
  have hr₀_ge := w.hr₀_ge
  have hr₀_le := w.hr₀_le_n'
  have h0_lt : 0 < w.n' := by omega
  have h1_lt : 1 < w.n' := by omega
  let v0 : Fin w.n' := ⟨0, h0_lt⟩
  let v1 : Fin w.n' := ⟨1, h1_lt⟩
  have h01 : w.G'.Adj v0 v1 := (w.G'.mem_edgeSet).mp (w.hclique.subset_edges _ w.hseed_mem)
  have hdeg0 : w.G'.degree v0 = 1 + k11 + k10 := by
    rw [← w.G'.card_neighborFinset_eq_degree, ← Fintype.card_fin (1 + k11 + k10), ← Finset.card_univ]
    refine Finset.card_bij
      (fun x hx =>
        if h : x.1 = 1 then ⟨0, by omega⟩
        else ⟨x.1 - 1, by
          have hadj := (w.G'.mem_neighborFinset v0 x).mp hx
          have hne0 : x.1 ≠ 0 := fun h0 => (w.G'.ne_of_adj hadj).symm (Fin.ext h0)
          have hlt_r : x.1 < w.r₀ := by
            by_contra hge
            exact (w.hR₀_out x (by omega)).1 hadj
          by_contra hge
          have hidx_lt : x.1 - (2 + k11 + k10) < k01 := by omega
          have hno0 := (hk01_adj (x.1 - (2 + k11 + k10)) hidx_lt).1
          have hxeq : (⟨2 + k11 + k10 + (x.1 - (2 + k11 + k10)), by omega⟩ : Fin w.n') = x :=
            Fin.ext (by dsimp; omega)
          rw [hxeq] at hno0
          exact hno0 hadj⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx1 x₂ hx2 h
      have hx1_adj := (w.G'.mem_neighborFinset v0 x₁).mp hx1
      have hx2_adj := (w.G'.mem_neighborFinset v0 x₂).mp hx2
      have hne1 : x₁.1 ≠ 0 := fun h0 => (w.G'.ne_of_adj hx1_adj).symm (Fin.ext h0)
      have hne2 : x₂.1 ≠ 0 := fun h0 => (w.G'.ne_of_adj hx2_adj).symm (Fin.ext h0)
      by_cases h1 : x₁.1 = 1 <;> by_cases h2 : x₂.1 = 1
      · exact Fin.ext (by omega)
      · simp only [dif_pos h1, dif_neg h2, Fin.mk.injEq] at h
        omega
      · simp only [dif_neg h1, dif_pos h2, Fin.mk.injEq] at h
        omega
      · simp only [dif_neg h1, dif_neg h2, Fin.mk.injEq] at h
        exact Fin.ext (by omega)
    · intro j _
      by_cases hj0 : j.1 = 0
      · refine ⟨v1, (w.G'.mem_neighborFinset v0 v1).mpr h01, ?_⟩
        apply Fin.ext
        simp [v1, hj0]
      · have hj_lt : j.1 - 1 < k11 + k10 := by have := j.2; omega
        have hj_adj : w.G'.Adj v0 ⟨2 + (j.1 - 1), by omega⟩ := by
          by_cases hjk : j.1 - 1 < k11
          · exact (hk11_adj (j.1 - 1) hjk).1
          · have hjk' : j.1 - 1 - k11 < k10 := by omega
            have ha := (hk10_adj (j.1 - 1 - k11) hjk').1
            have heq : (⟨2 + k11 + (j.1 - 1 - k11), by omega⟩ : Fin w.n') =
                ⟨2 + (j.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
            exact heq ▸ ha
        refine ⟨⟨2 + (j.1 - 1), by omega⟩, (w.G'.mem_neighborFinset v0 _).mpr hj_adj, ?_⟩
        apply Fin.ext
        have hne1 : (⟨2 + (j.1 - 1), by omega⟩ : Fin w.n').1 ≠ 1 := by dsimp; omega
        simp [dif_neg hne1]
        omega
  have hdeg1 : w.G'.degree v1 = 1 + k11 + k01 := by
    rw [← w.G'.card_neighborFinset_eq_degree, ← Fintype.card_fin (1 + k11 + k01), ← Finset.card_univ]
    refine Finset.card_bij
      (fun x hx =>
        if h0 : x.1 = 0 then ⟨0, by omega⟩
        else if hk : x.1 < 2 + k11 then ⟨x.1 - 1, by
          have hadj := (w.G'.mem_neighborFinset v1 x).mp hx
          have hne1 : x.1 ≠ 1 := fun h1 => (w.G'.ne_of_adj hadj).symm (Fin.ext h1)
          omega⟩
        else ⟨1 + k11 + (x.1 - (2 + k11 + k10)), by
          have hadj := (w.G'.mem_neighborFinset v1 x).mp hx
          have hne1 : x.1 ≠ 1 := fun h1 => (w.G'.ne_of_adj hadj).symm (Fin.ext h1)
          have hlt_r : x.1 < w.r₀ := by
            by_contra hge
            exact (w.hR₀_out x (by omega)).2 hadj
          have hge10 : 2 + k11 + k10 ≤ x.1 := by
            by_contra hlt10
            have hidx_lt : x.1 - (2 + k11) < k10 := by omega
            have hno1 := (hk10_adj (x.1 - (2 + k11)) hidx_lt).2
            have hxeq : (⟨2 + k11 + (x.1 - (2 + k11)), by omega⟩ : Fin w.n') = x :=
              Fin.ext (by dsimp; omega)
            rw [hxeq] at hno1
            exact hno1 hadj
          omega⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx1 x₂ hx2 h
      have hx1_adj := (w.G'.mem_neighborFinset v1 x₁).mp hx1
      have hx2_adj := (w.G'.mem_neighborFinset v1 x₂).mp hx2
      have hne1 : x₁.1 ≠ 1 := fun h1 => (w.G'.ne_of_adj hx1_adj).symm (Fin.ext h1)
      have hne2 : x₂.1 ≠ 1 := fun h1 => (w.G'.ne_of_adj hx2_adj).symm (Fin.ext h1)
      have hge10_1 : ¬ x₁.1 = 0 → ¬ x₁.1 < 2 + k11 → 2 + k11 + k10 ≤ x₁.1 := by
        intro h0 hk'
        by_contra hlt10
        have hidx_lt : x₁.1 - (2 + k11) < k10 := by omega
        have hno1 := (hk10_adj (x₁.1 - (2 + k11)) hidx_lt).2
        have hxeq : (⟨2 + k11 + (x₁.1 - (2 + k11)), by omega⟩ : Fin w.n') = x₁ :=
          Fin.ext (by dsimp; omega)
        rw [hxeq] at hno1
        exact hno1 hx1_adj
      have hge10_2 : ¬ x₂.1 = 0 → ¬ x₂.1 < 2 + k11 → 2 + k11 + k10 ≤ x₂.1 := by
        intro h0 hk'
        by_contra hlt10
        have hidx_lt : x₂.1 - (2 + k11) < k10 := by omega
        have hno1 := (hk10_adj (x₂.1 - (2 + k11)) hidx_lt).2
        have hxeq : (⟨2 + k11 + (x₂.1 - (2 + k11)), by omega⟩ : Fin w.n') = x₂ :=
          Fin.ext (by dsimp; omega)
        rw [hxeq] at hno1
        exact hno1 hx2_adj
      by_cases a0 : x₁.1 = 0 <;> by_cases b0 : x₂.1 = 0
      · exact Fin.ext (by omega)
      · by_cases bk : x₂.1 < 2 + k11
        · simp only [dif_pos a0, dif_neg b0, dif_pos bk, Fin.mk.injEq] at h; omega
        · have := hge10_2 b0 bk
          simp only [dif_pos a0, dif_neg b0, dif_neg bk, Fin.mk.injEq] at h; omega
      · by_cases ak : x₁.1 < 2 + k11
        · simp only [dif_neg a0, dif_pos ak, dif_pos b0, Fin.mk.injEq] at h; omega
        · have := hge10_1 a0 ak
          simp only [dif_neg a0, dif_neg ak, dif_pos b0, Fin.mk.injEq] at h; omega
      · by_cases ak : x₁.1 < 2 + k11 <;> by_cases bk : x₂.1 < 2 + k11
        · simp only [dif_neg a0, dif_neg b0, dif_pos ak, dif_pos bk, Fin.mk.injEq] at h
          exact Fin.ext (by omega)
        · have := hge10_2 b0 bk
          simp only [dif_neg a0, dif_neg b0, dif_pos ak, dif_neg bk, Fin.mk.injEq] at h
          omega
        · have := hge10_1 a0 ak
          simp only [dif_neg a0, dif_neg b0, dif_neg ak, dif_pos bk, Fin.mk.injEq] at h
          omega
        · have := hge10_1 a0 ak
          have := hge10_2 b0 bk
          simp only [dif_neg a0, dif_neg b0, dif_neg ak, dif_neg bk, Fin.mk.injEq] at h
          exact Fin.ext (by omega)
    · intro j _
      by_cases hj0 : j.1 = 0
      · refine ⟨v0, (w.G'.mem_neighborFinset v1 v0).mpr h01.symm, ?_⟩
        apply Fin.ext
        simp [v0, hj0]
      · by_cases hjk : j.1 < 1 + k11
        · have hi_lt : j.1 - 1 < k11 := by omega
          have hj_adj : w.G'.Adj v1 ⟨1 + j.1, by omega⟩ := by
            have heq : (⟨2 + (j.1 - 1), by omega⟩ : Fin w.n') = ⟨1 + j.1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            exact heq ▸ (hk11_adj (j.1 - 1) hi_lt).2
          refine ⟨⟨1 + j.1, by omega⟩, (w.G'.mem_neighborFinset v1 _).mpr hj_adj, ?_⟩
          have hne0 : (⟨1 + j.1, by omega⟩ : Fin w.n').1 ≠ 0 := by dsimp; omega
          have hlt2 : (⟨1 + j.1, by omega⟩ : Fin w.n').1 < 2 + k11 := by dsimp; omega
          apply Fin.ext
          simp only [dif_neg hne0, dif_pos hlt2]
          omega
        · have hi_lt : j.1 - (1 + k11) < k01 := by have := j.2; omega
          have hj_adj : w.G'.Adj v1 ⟨2 + k11 + k10 + (j.1 - (1 + k11)), by omega⟩ :=
            (hk01_adj (j.1 - (1 + k11)) hi_lt).2
          refine ⟨⟨2 + k11 + k10 + (j.1 - (1 + k11)), by omega⟩,
            (w.G'.mem_neighborFinset v1 _).mpr hj_adj, ?_⟩
          have hne0 : (⟨2 + k11 + k10 + (j.1 - (1 + k11)), by omega⟩ : Fin w.n').1 ≠ 0 := by
            dsimp; omega
          have hnot : ¬ (⟨2 + k11 + k10 + (j.1 - (1 + k11)), by omega⟩ : Fin w.n').1 < 2 + k11 := by
            dsimp; omega
          apply Fin.ext
          simp only [dif_neg hne0, dif_neg hnot]
          omega
  have hk11_eq : k11 = k11_count w := by
    unfold k11_count
    rw [← Fintype.card_fin k11, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun x hx => ⟨x.1 - 2, by
        rcases Finset.mem_inter.mp hx with ⟨hx0, hx1⟩
        have h0a := (w.G'.mem_neighborFinset v0 x).mp hx0
        have h1a := (w.G'.mem_neighborFinset v1 x).mp hx1
        have hne0 : x.1 ≠ 0 := fun h0 => (w.G'.ne_of_adj h0a).symm (Fin.ext h0)
        have hne1 : x.1 ≠ 1 := fun h1 => (w.G'.ne_of_adj h1a).symm (Fin.ext h1)
        by_contra hge
        have hlt_r : x.1 < w.r₀ := by
          by_contra hge_r
          exact (w.hR₀_out x (by omega)).1 h0a
        by_cases hlt10 : x.1 < 2 + k11 + k10
        · have hno1 := (hk10_adj (x.1 - (2 + k11)) (by omega)).2
          have hxeq : (⟨2 + k11 + (x.1 - (2 + k11)), by omega⟩ : Fin w.n') = x :=
            Fin.ext (by dsimp; omega)
          rw [hxeq] at hno1
          exact hno1 h1a
        · have hno0 := (hk01_adj (x.1 - (2 + k11 + k10)) (by omega)).1
          have hxeq : (⟨2 + k11 + k10 + (x.1 - (2 + k11 + k10)), by omega⟩ : Fin w.n') = x :=
            Fin.ext (by dsimp; omega)
          rw [hxeq] at hno0
          exact hno0 h0a⟩)
      ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx1 x₂ hx2 h
      rcases Finset.mem_inter.mp hx1 with ⟨hx10, hx11⟩
      rcases Finset.mem_inter.mp hx2 with ⟨hx20, hx21⟩
      have h1a0 := (w.G'.mem_neighborFinset v0 x₁).mp hx10
      have h1a1 := (w.G'.mem_neighborFinset v1 x₁).mp hx11
      have h2a0 := (w.G'.mem_neighborFinset v0 x₂).mp hx20
      have h2a1 := (w.G'.mem_neighborFinset v1 x₂).mp hx21
      have hne10 : x₁.1 ≠ 0 := fun h0 => (w.G'.ne_of_adj h1a0).symm (Fin.ext h0)
      have hne11 : x₁.1 ≠ 1 := fun h1 => (w.G'.ne_of_adj h1a1).symm (Fin.ext h1)
      have hne20 : x₂.1 ≠ 0 := fun h0 => (w.G'.ne_of_adj h2a0).symm (Fin.ext h0)
      have hne21 : x₂.1 ≠ 1 := fun h1 => (w.G'.ne_of_adj h2a1).symm (Fin.ext h1)
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)
    · intro j _
      have ha := hk11_adj j.1 j.2
      refine ⟨⟨2 + j.1, by omega⟩, Finset.mem_inter.mpr
        ⟨(w.G'.mem_neighborFinset v0 _).mpr ha.1, (w.G'.mem_neighborFinset v1 _).mpr ha.2⟩, ?_⟩
      exact Fin.ext (by dsimp; omega)
  exact ⟨hdeg0, hdeg1, hk11_eq⟩

theorem ProfileStage1Witness.deg0_eq {Δ T : ℕ} (w : ProfileStage1Witness Δ T) :
    w.G'.degree ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ = 1 + w.k11 + w.k10 :=
  (profile_deg_k11_eq w.toReducedWitness w.k11 w.k10 w.k01 w.hk_sum
    w.hk11_adj w.hk10_adj w.hk01_adj).1

theorem ProfileStage1Witness.deg1_eq {Δ T : ℕ} (w : ProfileStage1Witness Δ T) :
    w.G'.degree ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ = 1 + w.k11 + w.k01 :=
  (profile_deg_k11_eq w.toReducedWitness w.k11 w.k10 w.k01 w.hk_sum
    w.hk11_adj w.hk10_adj w.hk01_adj).2.1

theorem ProfileStage1Witness.k11_eq_k11_count {Δ T : ℕ} (w : ProfileStage1Witness Δ T) :
    w.k11 = k11_count w.toReducedWitness :=
  (profile_deg_k11_eq w.toReducedWitness w.k11 w.k10 w.k01 w.hk_sum
    w.hk11_adj w.hk10_adj w.hk01_adj).2.2

theorem ProfileSortedWitness.k11_eq_k11_count {Δ T : ℕ} (w : ProfileSortedWitness Δ T) :
    w.k11 = k11_count w.toReducedWitness :=
  (profile_deg_k11_eq w.toReducedWitness w.k11 w.k10 w.k01 w.hk_sum
    w.hk11_adj w.hk10_adj w.hk01_adj).2.2

/-! ### 3. Invariant-Preserving Stage-1 and Stage-3 Sorting -/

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
      exact le_trans hci (hf j i hji)
    have hcard : (Finset.univ.filter fun j : Fin m => j.1 ≤ i.1).card = i.1 + 1 := by
      conv_rhs => rw [← Fintype.card_fin (i.1 + 1), ← Finset.card_univ]
      refine Finset.card_bij (fun (j : Fin m) (hj : j ∈ Finset.univ.filter fun j : Fin m => j.1 ≤ i.1) =>
          (⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩
    have := Finset.card_le_card hsub
    omega

/-- Invariant-preserving Stage-1 sort (`S` sorted into `S11 | S10 | S01`, establishing `SB1`). -/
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
  obtain ⟨πS, hπS⟩ := exists_perm_antitone keyS
  let eS : Equiv.Perm (Fin w.n') := liftBlockPerm 2 w.r₀ w.n' w.hr₀_ge w.hr₀_le_n' πS
  have heS0 : eS ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := liftBlockPerm_apply_of_lt _ _ _ (by dsimp; omega)
  have heS1 : eS ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := liftBlockPerm_apply_of_lt _ _ _ (by dsimp; omega)
  have heSR : ∀ v : Fin w.n', (eS v).1 < w.r₀ ↔ v.1 < w.r₀ := by
    intro v; rw [← not_le, liftBlockPerm_ge_b_iff w.hr₀_ge w.hr₀_le_n' πS v, not_le]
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
      liftBlockPerm_apply_in w.hr₀_ge w.hr₀_le_n' πS i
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
      have h1 : ¬ w_tr.G'.Adj ⟨1, h1_lt⟩ ⟨2 + k11 + i, by have := w.hr₀_le_n'; omega⟩ := by
        intro ha
        have heq : (⟨2 + (k11 + i), by have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n') =
            ⟨2 + k11 + i, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
        have : k11 + i < k11 := (hk11_adj1 ⟨k11 + i, hlt⟩).mpr ⟨heq ▸ h0, heq ▸ ha⟩
        omega
      have heq : (⟨2 + (k11 + i), by have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n') =
          ⟨2 + k11 + i, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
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
    hSB1_0 := fun s hs hadj => by
      rw [hw1r] at hs
      have heq : (⟨2 + (s + 1), by have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n') =
          ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
      have h0 := (hk12_adj1 ⟨s + 1, by omega⟩).mpr (heq ▸ hadj)
      exact (hk12_adj1 ⟨s, by omega⟩).mp (by dsimp at h0 ⊢; omega)
    hSB1_1 := fun s hs h0s h0s1 h1s1 => by
      rw [hw1r] at hs
      have heq : (⟨2 + (s + 1), by have := w.hr₀_le_n'; omega⟩ : Fin w_tr.n') =
          ⟨3 + s, by have := w.hr₀_le_n'; omega⟩ := Fin.ext (by dsimp; omega)
      have h11 := (hk11_adj1 ⟨s + 1, by omega⟩).mpr ⟨heq ▸ h0s1, heq ▸ h1s1⟩
      exact ((hk11_adj1 ⟨s, by omega⟩).mp (by dsimp at h11 ⊢; omega)).2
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
    calc (w.G'.comap eS).degree ⟨0, h0_lt⟩
        = w.G'.degree (eS ⟨0, h0_lt⟩) := by convert degree_comap_equiv w.G' eS.symm ⟨0, h0_lt⟩ <;> rfl
      _ = w.G'.degree ⟨0, h0_lt⟩ := by rw [heS0]
  have hdeg1_pres : w₁.G'.degree ⟨1, h1_lt⟩ = w.G'.degree ⟨1, h1_lt⟩ := by
    change (w.G'.comap eS).degree ⟨1, h1_lt⟩ = w.G'.degree ⟨1, h1_lt⟩
    calc (w.G'.comap eS).degree ⟨1, h1_lt⟩
        = w.G'.degree (eS ⟨1, h1_lt⟩) := by convert degree_comap_equiv w.G' eS.symm ⟨1, h1_lt⟩ <;> rfl
      _ = w.G'.degree ⟨1, h1_lt⟩ := by rw [heS1]
  refine ⟨w₁, rfl, rfl, ?_, hdeg0_pres, hdeg1_pres, hP eS hwP⟩
  exact w₁.k11_eq_k11_count.trans hk11_pres

/-- Invariant-preserving Stage-3 sort (`O` sorted by binary incidence vector to `S`, establishing
    `SB2` while fixing `{0, 1} ∪ S` and preserving `(k11, k10, k01)`). -/
theorem sort_stage3_inv {Δ T : ℕ} (w₁ : ProfileStage1Witness Δ T)
    (P : ∀ {W : Type}, SimpleGraph W → Prop)
    (hP : ∀ e : Equiv.Perm (Fin w₁.n'), P w₁.G' → P (w₁.G'.comap e))
    (hw₁P : P w₁.G') :
    ∃ sw : ProfileSortedWitness Δ T,
      sw.n' = w₁.n' ∧ sw.r₀ = w₁.r₀ ∧
      sw.k11 = w₁.k11 ∧ sw.k10 = w₁.k10 ∧ sw.k01 = w₁.k01 ∧
      P sw.G' := by
  have h0_lt : 0 < w₁.n' := by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
  have h1_lt : 1 < w₁.n' := by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
  let vecO : Fin (w₁.n' - w₁.r₀) → List Bool := fun o =>
    (List.range (w₁.r₀ - 2)).map fun s =>
      if hs : 2 + s < w₁.n' then
        decide (w₁.G'.Adj ⟨2 + s, hs⟩ ⟨w₁.r₀ + o.1, by have := o.2; omega⟩)
      else false
  let keyO : Fin (w₁.n' - w₁.r₀) → ℕ := fun o => boolListVal (vecO o)
  obtain ⟨πO, hπO⟩ := exists_perm_antitone keyO
  let eO : Equiv.Perm (Fin w₁.n') := liftBlockPerm w₁.r₀ w₁.n' w₁.n' w₁.hr₀_le_n' le_rfl πO
  have heO_lt : ∀ v : Fin w₁.n', v.1 < w₁.r₀ → eO v = v := fun v hv =>
    liftBlockPerm_apply_of_lt w₁.hr₀_le_n' le_rfl πO hv
  have heO0 : eO ⟨0, h0_lt⟩ = ⟨0, h0_lt⟩ := heO_lt _ (by dsimp; have := w₁.hr₀_ge; omega)
  have heO1 : eO ⟨1, h1_lt⟩ = ⟨1, h1_lt⟩ := heO_lt _ (by dsimp; have := w₁.hr₀_ge; omega)
  have heOR : ∀ v : Fin w₁.n', (eO v).1 < w₁.r₀ ↔ v.1 < w₁.r₀ :=
    liftBlockPerm_lt_a_iff w₁.hr₀_le_n' le_rfl πO
  let w_tr : ReducedWitness Δ T := transportWitness w₁.toReducedWitness eO heO0 heO1 heOR
  have hw_n : w_tr.n' = w₁.n' := rfl
  have hw_r : w_tr.r₀ = w₁.r₀ := rfl
  have hSB2 : ∀ o : ℕ, (ho : w_tr.r₀ + o + 1 < w_tr.n') →
      lexGeBool
        ((List.range (w_tr.r₀ - 2)).map fun s =>
          if hs : 2 + s < w_tr.n' then decide (w_tr.G'.Adj ⟨2 + s, hs⟩ ⟨w_tr.r₀ + o, by omega⟩) else false)
        ((List.range (w_tr.r₀ - 2)).map fun s =>
          if hs : 2 + s < w_tr.n' then decide (w_tr.G'.Adj ⟨2 + s, hs⟩ ⟨w_tr.r₀ + o + 1, ho⟩) else false) := by
    intro o ho
    have ho' : w₁.r₀ + o + 1 < w₁.n' := ho
    let i : Fin (w₁.n' - w₁.r₀) := ⟨o, by omega⟩
    let j : Fin (w₁.n' - w₁.r₀) := ⟨o + 1, by omega⟩
    have hle : boolListVal (vecO (πO j)) ≤ boolListVal (vecO (πO i)) :=
      hπO i j (by simp [i, j, Fin.le_def])
    have hlex : lexGeBool (vecO (πO i)) (vecO (πO j)) :=
      (boolListVal_le_iff_lexGeBool (by simp [vecO])).mp hle
    have hvi : ((List.range (w_tr.r₀ - 2)).map fun s =>
          if hs : 2 + s < w_tr.n' then decide (w_tr.G'.Adj ⟨2 + s, hs⟩ ⟨w_tr.r₀ + o, by omega⟩) else false) =
        vecO (πO i) := by
      refine List.map_congr_left fun s hs => ?_
      have hs' := List.mem_range.mp hs
      have h2lt : 2 + s < w₁.n' := by have := w₁.hr₀_le_n'; omega
      have hfix : eO ⟨2 + s, h2lt⟩ = ⟨2 + s, h2lt⟩ := heO_lt _ (by dsimp; omega)
      have hei : eO ⟨w₁.r₀ + o, by omega⟩ = ⟨w₁.r₀ + (πO i).1, by have := (πO i).2; omega⟩ :=
        liftBlockPerm_apply_in w₁.hr₀_le_n' le_rfl πO i
      change (if hs : 2 + s < w₁.n' then
          decide (w₁.G'.Adj (eO ⟨2 + s, hs⟩) (eO ⟨w₁.r₀ + o, by omega⟩))
        else false) =
        (if hs : 2 + s < w₁.n' then
          decide (w₁.G'.Adj ⟨2 + s, hs⟩ ⟨w₁.r₀ + (πO i).1, by have := (πO i).2; omega⟩)
        else false)
      rw [dif_pos h2lt, dif_pos h2lt]
      exact decide_eq_decide.mpr (by rw [hfix, hei])
    have hvj : ((List.range (w_tr.r₀ - 2)).map fun s =>
          if hs : 2 + s < w_tr.n' then decide (w_tr.G'.Adj ⟨2 + s, hs⟩ ⟨w_tr.r₀ + o + 1, ho⟩) else false) =
        vecO (πO j) := by
      refine List.map_congr_left fun s hs => ?_
      have hs' := List.mem_range.mp hs
      have h2lt : 2 + s < w₁.n' := by have := w₁.hr₀_le_n'; omega
      have hfix : eO ⟨2 + s, h2lt⟩ = ⟨2 + s, h2lt⟩ := heO_lt _ (by dsimp; omega)
      have hej : eO ⟨w₁.r₀ + o + 1, ho'⟩ = ⟨w₁.r₀ + (πO j).1, by have := (πO j).2; omega⟩ := by
        have hidx : (⟨w₁.r₀ + o + 1, ho'⟩ : Fin w₁.n') = ⟨w₁.r₀ + j.1, by have := j.2; omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        rw [hidx]
        exact liftBlockPerm_apply_in w₁.hr₀_le_n' le_rfl πO j
      change (if hs : 2 + s < w₁.n' then
          decide (w₁.G'.Adj (eO ⟨2 + s, hs⟩) (eO ⟨w₁.r₀ + o + 1, ho'⟩))
        else false) =
        (if hs : 2 + s < w₁.n' then
          decide (w₁.G'.Adj ⟨2 + s, hs⟩ ⟨w₁.r₀ + (πO j).1, by have := (πO j).2; omega⟩)
        else false)
      rw [dif_pos h2lt, dif_pos h2lt]
      exact decide_eq_decide.mpr (by rw [hfix, hej])
    rw [hvi, hvj]
    exact hlex
  refine ⟨{
    toReducedWitness := w_tr
    k11 := w₁.k11
    k10 := w₁.k10
    k01 := w₁.k01
    hk_sum := w₁.hk_sum
    hk_deg0 := w₁.hk_deg0
    hk_deg1 := w₁.hk_deg1
    hk11_adj := fun i hi => by
      have hlt : 2 + i < w₁.n' := by have := w₁.hk_sum; have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
      have hfix := heO_lt ⟨2 + i, hlt⟩ (by dsimp; have := w₁.hk_sum; omega)
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + i, hlt⟩) ∧ w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + i, hlt⟩)
      rw [heO0, heO1, hfix]; exact w₁.hk11_adj i hi
    hk10_adj := fun i hi => by
      have hlt : 2 + w₁.k11 + i < w₁.n' := by have := w₁.hk_sum; have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
      have hfix := heO_lt ⟨2 + w₁.k11 + i, hlt⟩ (by dsimp; have := w₁.hk_sum; omega)
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + w₁.k11 + i, hlt⟩) ∧
        ¬ w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + w₁.k11 + i, hlt⟩)
      rw [heO0, heO1, hfix]; exact w₁.hk10_adj i hi
    hk01_adj := fun i hi => by
      have hlt : 2 + w₁.k11 + w₁.k10 + i < w₁.n' := by
        have := w₁.hk_sum; have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega
      have hfix := heO_lt ⟨2 + w₁.k11 + w₁.k10 + i, hlt⟩ (by dsimp; have := w₁.hk_sum; omega)
      change ¬ w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + w₁.k11 + w₁.k10 + i, hlt⟩) ∧
        w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + w₁.k11 + w₁.k10 + i, hlt⟩)
      rw [heO0, heO1, hfix]; exact w₁.hk01_adj i hi
    hSB1_0 := fun s hs hadj => by
      have h2lt : 2 + s < w₁.n' := by have := w₁.hr₀_le_n'; omega
      have h3lt : 3 + s < w₁.n' := by have := w₁.hr₀_le_n'; omega
      have h2 := heO_lt ⟨2 + s, h2lt⟩ (by dsimp; omega)
      have h3 := heO_lt ⟨3 + s, h3lt⟩ (by dsimp; omega)
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨3 + s, h3lt⟩) at hadj
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + s, h2lt⟩)
      rw [heO0, h3] at hadj; rw [heO0, h2]; exact w₁.hSB1_0 s hs hadj
    hSB1_1 := fun s hs h0s h0s1 h1s1 => by
      have h2lt : 2 + s < w₁.n' := by have := w₁.hr₀_le_n'; omega
      have h3lt : 3 + s < w₁.n' := by have := w₁.hr₀_le_n'; omega
      have h2 := heO_lt ⟨2 + s, h2lt⟩ (by dsimp; omega)
      have h3 := heO_lt ⟨3 + s, h3lt⟩ (by dsimp; omega)
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨2 + s, h2lt⟩) at h0s
      change w₁.G'.Adj (eO ⟨0, h0_lt⟩) (eO ⟨3 + s, h3lt⟩) at h0s1
      change w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨3 + s, h3lt⟩) at h1s1
      change w₁.G'.Adj (eO ⟨1, h1_lt⟩) (eO ⟨2 + s, h2lt⟩)
      rw [heO0, h2] at h0s; rw [heO0, h3] at h0s1; rw [heO1, h3] at h1s1; rw [heO1, h2]
      exact w₁.hSB1_1 s hs h0s h0s1 h1s1
    hSB2 := hSB2
  }, rfl, rfl, rfl, rfl, rfl, hP eO hw₁P⟩

/-! ### 4. End-to-End Δ=5 C6-Free Witness Pipelines -/

/-- **Primary End-to-End Δ=5 C6-Free Witness Pipeline** (Recommended `D5_NEXT_PLAN §5 items 2–3`):
    59 cells (`casesD5C6`), unordered `k10 ≥ k01` (`profiles5`), tight `(16, 9, (1, 3, 3))` exclusion,
    and `C6Free` preserved on the `ProfileSortedWitness 5 16`. -/
theorem c6free_d5_reduce_and_sort_unordered {N : ℕ}
    (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G 5)
    (C : Finset (Sym2 (Fin N))) (hC : Erdos149.IsStrongClique G C 16)
    (hC6 : C6Free G) :
    ∃ sw : ProfileSortedWitness 5 16,
      (sw.n', sw.r₀) ∈ casesD5C6 ∧
      (sw.k11, sw.k10, sw.k01) ∈ profiles5 sw.r₀ ∧
      (sw.r₀ = 9 → 1 ≤ sw.k11 → sw.n' ≤ 15) ∧
      C6Free sw.G' := by
  obtain ⟨w₀⟩ := strong_clique_reduction6_c6 (by omega : 1 ≤ 16) G hΔ C hC hC6
  have ⟨hmem, hr9_tight⟩ := lemma4_bounds_5_16_c6_tight w₀
  let w₁ := orientAnchorDeg w₀.toReducedWitness
  obtain ⟨hn1, hr1, hk11_1, hdeg_le, hC6_1⟩ :=
    orientAnchorDeg_spec w₀.toReducedWitness (fun {W} H => C6Free H)
      (fun e h => C6Free.comap_equiv e h) w₀.hC6Free
  obtain ⟨w₂, hn2, hr2, hk11_2, hdeg0_2, hdeg1_2, hC6_2⟩ :=
    sort_stage1_inv w₁ (fun {W} H => C6Free H) (fun e h => C6Free.comap_equiv e h) hC6_1
  obtain ⟨sw, hn3, hr3, hk11_3, hk10_3, hk01_3, hC6_3⟩ :=
    sort_stage3_inv w₂ (fun {W} H => C6Free H) (fun e h => C6Free.comap_equiv e h) hC6_2
  have hk01_le_k10 : sw.k01 ≤ sw.k10 := by
    have h0_eq : 1 + w₂.k11 + w₂.k10 = w₁.G'.degree ⟨0, by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega⟩ :=
      w₂.deg0_eq.symm.trans hdeg0_2
    have h1_eq : 1 + w₂.k11 + w₂.k01 = w₁.G'.degree ⟨1, by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega⟩ :=
      w₂.deg1_eq.symm.trans hdeg1_2
    have hle10 : w₁.G'.degree ⟨1, by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega⟩ ≤
        w₁.G'.degree ⟨0, by have := w₁.hr₀_ge; have := w₁.hr₀_le_n'; omega⟩ := hdeg_le
    have hle : w₂.k01 ≤ w₂.k10 := by omega
    rw [hk01_3, hk10_3]
    exact hle
  have hprof : (sw.k11, sw.k10, sw.k01) ∈ profiles5 sw.r₀ :=
    (mem_profiles5_iff sw.hr₀_ge).mpr ⟨sw.hk_sum, sw.hk_deg0, sw.hk_deg1, hk01_le_k10⟩
  have hmem_sw : (sw.n', sw.r₀) ∈ casesD5C6 := by
    rw [hn3, hn2, hn1, hr3, hr2, hr1]
    exact hmem
  have htight_sw : sw.r₀ = 9 → 1 ≤ sw.k11 → sw.n' ≤ 15 := by
    intro hr9 hk1
    have hr9_0 : w₀.r₀ = 9 := by rw [← hr1, ← hr2, ← hr3]; exact hr9
    have hk1_0 : 1 ≤ k11_count w₀.toReducedWitness := by
      rw [← hk11_1, ← hk11_2, ← hk11_3]; exact hk1
    have hn_0 := hr9_tight hr9_0 hk1_0
    have hn_eq : sw.n' = w₀.n' := hn3.trans (hn2.trans hn1)
    omega
  exact ⟨sw, hmem_sw, hprof, htight_sw, hC6_3⟩

/-- Fallback 1 (`§5 item 2` alternative without `(e1)`): 72 cells `casesD5` + `k10 ≥ k01`. -/
theorem c6free_d5_reduce_and_sort_72_unordered {N : ℕ}
    (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G 5)
    (C : Finset (Sym2 (Fin N))) (hC : Erdos149.IsStrongClique G C 16)
    (hC6 : C6Free G) :
    ∃ sw : ProfileSortedWitness 5 16,
      (sw.n', sw.r₀) ∈ casesD5 ∧
      (sw.k11, sw.k10, sw.k01) ∈ profiles5 sw.r₀ ∧
      C6Free sw.G' := by
  obtain ⟨sw, hmem, hprof, _, hC6_sw⟩ := c6free_d5_reduce_and_sort_unordered G hΔ C hC hC6
  exact ⟨sw, casesD5C6_subset_casesD5 _ hmem, hprof, hC6_sw⟩

/-- Fallback 2 (`§5 item 3` alternative without `(a1)`): 59 cells `casesD5C6` + ordered profiles. -/
theorem c6free_d5_reduce_and_sort_ordered {N : ℕ}
    (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G 5)
    (C : Finset (Sym2 (Fin N))) (hC : Erdos149.IsStrongClique G C 16)
    (hC6 : C6Free G) :
    ∃ sw : ProfileSortedWitness 5 16,
      (sw.n', sw.r₀) ∈ casesD5C6 ∧
      (sw.k11, sw.k10, sw.k01) ∈ profiles5Ordered sw.r₀ ∧
      (sw.r₀ = 9 → 1 ≤ sw.k11 → sw.n' ≤ 15) ∧
      C6Free sw.G' := by
  obtain ⟨sw, hmem, hprof, htight, hC6_sw⟩ := c6free_d5_reduce_and_sort_unordered G hΔ C hC hC6
  have hprof' : (sw.k11, sw.k10, sw.k01) ∈ profiles5Ordered sw.r₀ := by
    have h := (mem_profiles5_iff sw.hr₀_ge).mp hprof
    exact (mem_profiles5Ordered_iff sw.hr₀_ge).mpr ⟨h.1, h.2.1, h.2.2.1⟩
  exact ⟨sw, hmem, hprof', htight, hC6_sw⟩

/-- Live integration check confirming `ProfileSortedWitness.toSortedWitness` plugs directly into
    `l149/Soundness.lean`'s `sorted_witness_sat_cnfGen_base` with zero adapters. -/
theorem c6free_d5_base_cnfGen_sat {N : ℕ}
    (G : SimpleGraph (Fin N)) (hΔ : Erdos149.MaxDegreeLe G 5)
    (C : Finset (Sym2 (Fin N))) (hC : Erdos149.IsStrongClique G C 16)
    (hC6 : C6Free G) :
    ∃ sw : ProfileSortedWitness 5 16,
      (sw.n', sw.r₀) ∈ casesD5C6 ∧
      (sw.k11, sw.k10, sw.k01) ∈ profiles5 sw.r₀ ∧
      (sw.r₀ = 9 → 1 ≤ sw.k11 → sw.n' ≤ 15) ∧
      C6Free sw.G' ∧
      ∃ σ : ℕ → Bool,
        (∀ v < baseTop sw.n', σ v = baseAssign sw.n' sw.G' sw.C' v) ∧
        evalCNF σ (cnfGen sw.n' sw.r₀ 5 16).1 = true := by
  obtain ⟨sw, h1, h2, h3, h4⟩ := c6free_d5_reduce_and_sort_unordered G hΔ C hC hC6
  exact ⟨sw, h1, h2, h3, h4, sorted_witness_sat_cnfGen_base sw.toSortedWitness⟩

#print axioms profiles5_lengths
#print axioms profiles5Ordered_lengths
#print axioms profiles5_r10_eq
#print axioms mem_profiles5_iff
#print axioms mem_profiles5Ordered_iff
#print axioms ProfileStage1Witness.deg0_eq
#print axioms ProfileStage1Witness.deg1_eq
#print axioms ProfileStage1Witness.k11_eq_k11_count
#print axioms ProfileSortedWitness.k11_eq_k11_count
#print axioms sort_stage1_inv
#print axioms sort_stage3_inv
#print axioms c6free_d5_reduce_and_sort_unordered
#print axioms c6free_d5_reduce_and_sort_72_unordered
#print axioms c6free_d5_reduce_and_sort_ordered
#print axioms c6free_d5_base_cnfGen_sat

end Erdos149
