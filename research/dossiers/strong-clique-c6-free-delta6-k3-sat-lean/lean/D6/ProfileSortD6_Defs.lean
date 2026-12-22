module

public import D6.Core.Budget_A

/-!
# D6.ProfileSortD6_Defs

Anchor profiles `profiles6` / `profiles6Ordered` (`Δ = 6`), `mem_profiles6_iff`,
`ProfileStage1Witness` (`S` partitioned into `S11 | S10 | S01` with `SB1`),
and degree/`k11` identities (`profile_deg_k11_eq`).
-/

namespace D6

open scoped Classical
open SimpleGraph Finset

@[expose] public section

def profiles6Ordered (r0 : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (r0 - 1)).flatMap fun k11 =>
    (List.range (r0 - 1 - k11)).filterMap fun k10 =>
      let k01 := r0 - 2 - k11 - k10
      if k11 + k10 ≤ 5 ∧ k11 + k01 ≤ 5 then some (k11, k10, k01) else none

def profiles6 (r0 : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (r0 - 1)).flatMap fun k11 =>
    (List.range (r0 - 1 - k11)).filterMap fun k10 =>
      let k01 := r0 - 2 - k11 - k10
      if k11 + k10 ≤ 5 ∧ k11 + k01 ≤ 5 ∧ k01 ≤ k10 then some (k11, k10, k01) else none

theorem profiles6_lengths :
    (profiles6 6).length = 9 ∧ (profiles6 7).length = 12 ∧
    (profiles6 8).length = 9 ∧ (profiles6 9).length = 6 ∧
    (profiles6 10).length = 4 ∧ (profiles6 11).length = 2 ∧
    (profiles6 12).length = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem profiles6_r12_eq : profiles6 12 = [(0, 5, 5)] := rfl

theorem mem_profiles6Ordered_iff {r0 k11 k10 k01 : ℕ} (hr0 : 2 ≤ r0) :
    (k11, k10, k01) ∈ profiles6Ordered r0 ↔
      k11 + k10 + k01 = r0 - 2 ∧ k11 + k10 ≤ 5 ∧ k11 + k01 ≤ 5 := by
  unfold profiles6Ordered
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨h1, h2⟩, rfl, rfl, rfl⟩
    omega
  · rintro ⟨hsum, h1, h2⟩
    refine ⟨k11, by omega, k10, by omega, ⟨h1, by omega⟩, rfl, rfl, by omega⟩

theorem mem_profiles6_iff {r0 k11 k10 k01 : ℕ} (hr0 : 2 ≤ r0) :
    (k11, k10, k01) ∈ profiles6 r0 ↔
      k11 + k10 + k01 = r0 - 2 ∧ k11 + k10 ≤ 5 ∧ k11 + k01 ≤ 5 ∧ k01 ≤ k10 := by
  unfold profiles6
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, ⟨h1, h2, h3⟩, rfl, rfl, rfl⟩
    omega
  · rintro ⟨hsum, h1, h2, h3⟩
    refine ⟨k11, by omega, k10, by omega, ⟨h1, by omega, by omega⟩, rfl, rfl, by omega⟩

structure ProfileStage1Witness (Δ T : ℕ) extends ReducedWitness Δ T where
  k11 : ℕ
  k10 : ℕ
  k01 : ℕ
  hk_sum : k11 + k10 + k01 = r₀ - 2
  hk_deg0 : k11 + k10 ≤ Δ - 1
  hk_deg1 : k11 + k01 ≤ Δ - 1
  hk11_adj : ∀ i : ℕ, ∀ hi : i < k11,
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hk10_adj : ∀ i : ℕ, ∀ hi : i < k10,
    G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    ¬ G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hk01_adj : ∀ i : ℕ, ∀ hi : i < k01,
    ¬ G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + k10 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩ ∧
    G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
      ⟨2 + k11 + k10 + i, by have := hk_sum; have := hr₀_ge; have := hr₀_le_n'; omega⟩
  hsorted_S : ∀ s : ℕ, ∀ hs : s + 1 < r₀ - 2,
    (G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + (s + 1), by have := hr₀_le_n'; omega⟩ →
     G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + s, by have := hr₀_le_n'; omega⟩) ∧
    (G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + s, by have := hr₀_le_n'; omega⟩ →
     G'.Adj ⟨0, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + (s + 1), by have := hr₀_le_n'; omega⟩ →
     G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + (s + 1), by have := hr₀_le_n'; omega⟩ →
     G'.Adj ⟨1, by have := hr₀_ge; have := hr₀_le_n'; omega⟩
            ⟨2 + s, by have := hr₀_le_n'; omega⟩)

lemma profile_deg_k11_eq {Δ T : ℕ} (w : ReducedWitness Δ T)
    (k11 k10 k01 : ℕ) (hk_sum : k11 + k10 + k01 = w.r₀ - 2)
    (hk11_adj : ∀ i : ℕ, ∀ hi : i < k11,
      w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∧
      w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (hk10_adj : ∀ i : ℕ, ∀ hi : i < k10,
      w.G'.Adj ⟨0, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + k11 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩ ∧
      ¬ w.G'.Adj ⟨1, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩
        ⟨2 + k11 + i, by have := w.hr₀_ge; have := w.hr₀_le_n'; omega⟩)
    (hk01_adj : ∀ i : ℕ, ∀ hi : i < k01,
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
            rw [← heq]; exact ha
        refine ⟨⟨2 + (j.1 - 1), by omega⟩, (w.G'.mem_neighborFinset v0 _).mpr hj_adj, ?_⟩
        apply Fin.ext
        have hne1 : (⟨2 + (j.1 - 1), by omega⟩ : Fin w.n').1 ≠ 1 := by dsimp; omega
        rw [dif_neg hne1]
        dsimp only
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
            rw [← heq]; exact (hk11_adj (j.1 - 1) hi_lt).2
          refine ⟨⟨1 + j.1, by omega⟩, (w.G'.mem_neighborFinset v1 _).mpr hj_adj, ?_⟩
          have hne0 : (⟨1 + j.1, by omega⟩ : Fin w.n').1 ≠ 0 := by dsimp; omega
          have hlt2 : (⟨1 + j.1, by omega⟩ : Fin w.n').1 < 2 + k11 := by dsimp; omega
          apply Fin.ext
          rw [dif_neg hne0, dif_pos hlt2]
          dsimp only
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
          rw [dif_neg hne0, dif_neg hnot]
          dsimp only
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

end

end D6
