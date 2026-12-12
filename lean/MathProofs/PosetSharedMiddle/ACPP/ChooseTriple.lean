import MathProofs.PosetSharedMiddle.ACPP.Structure

/-!
# ACPP v2, Lemma 4.1 (choosing a BFT triple)

`acppLemma41`: if `G(P)` is connected and `n ≥ 3`, then for every listing `v₁, …, vₙ` of the
elements in nondecreasing order of height there is `k` with `(v_k, v_{k+1}, v_{k+2})` a BFT
triple and `max{|d_k|, |d_{k+2}|} = M`. The proof is ACPP's: `d₁ ≥ 0`, `dₙ ≤ 0`,
`d₁ + d₂ ≥ 0`, `d_{n-1} + dₙ ≤ 0` locate an index of maximal displacement, and a chain
`x ≺ y ≺ z` is excluded by an element incomparable with `y`.
-/

namespace PosetSharedMiddle

variable {α : Type} [PartialOrder α] [Fintype α]

theorem abs_disp_le_maxDisp (v : Fin (Fintype.card α) ≃ α) (i : Fin (Fintype.card α)) :
    |disp v i| ≤ maxDisp v :=
  le_ciSup (f := fun i => |disp v i|) (Set.finite_range _).bddAbove i

theorem exists_abs_disp_eq (v : Fin (Fintype.card α) ≃ α) (hn : 0 < Fintype.card α) :
    ∃ i, |disp v i| = maxDisp v := by
  have : Nonempty (Fin (Fintype.card α)) := ⟨⟨0, hn⟩⟩
  exact exists_eq_ciSup_of_finite

omit [Fintype α] in
/-- In a connected incomparability graph with two distinct elements `y ≠ u`, the element `y` is
incomparable with some element. -/
theorem exists_incomp_of_connected (hconn : (incompGraph α).Connected) {y u : α} (hyu : y ≠ u) :
    ∃ w, Incomp y w := by
  obtain ⟨p⟩ := hconn.preconnected y u
  cases p with
  | nil => exact absurd rfl hyu
  | cons h _ => exact ⟨_, h⟩

/-- **ACPP v2, Lemma 4.1.** -/
theorem acppLemma41 : ACPPLemma41 := by
  intro α _ _ hconn hn v hmono
  -- displacements indexed by natural numbers
  let d : ℕ → ℝ := fun i => if h : i < Fintype.card α then disp v ⟨i, h⟩ else 0
  have hd : ∀ i (h : i < Fintype.card α), disp v ⟨i, h⟩ = d i := fun i h => by
    simp only [d]
    rw [dite_eq_left h]
  have hdisp : ∀ i (h : i < Fintype.card α), d i = height (v ⟨i, h⟩) - ((i : ℝ) + 1) :=
    fun i h => by
      rw [← hd i h]
      rfl
  have hM : ∀ i, i < Fintype.card α → |d i| ≤ maxDisp v := fun i h =>
    (hd i h) ▸ abs_disp_le_maxDisp v ⟨i, h⟩
  obtain ⟨i0, hi0⟩ := exists_abs_disp_eq v (by omega)
  rw [hd i0.1 i0.2] at hi0
  have hM0 : 0 ≤ maxDisp v := (abs_nonneg _).trans (hM 0 (by omega))
  -- the four boundary facts
  have hv01 : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val (v.injective h)
    simp at this
  have hvn : v ⟨Fintype.card α - 2, by omega⟩ ≠ v ⟨Fintype.card α - 1, by omega⟩ := fun h => by
    have := congrArg Fin.val (v.injective h)
    simp only at this
    omega
  have hc1 : ((Fintype.card α - 1 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hc2 : ((Fintype.card α - 2 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hd0 : 0 ≤ d 0 := by
    rw [hdisp 0 (by omega)]
    have := one_le_height (v ⟨0, by omega⟩)
    push_cast
    linarith
  have hdn : d (Fintype.card α - 1) ≤ 0 := by
    rw [hdisp (Fintype.card α - 1) (by omega), hc1]
    have := height_le_card (v ⟨Fintype.card α - 1, by omega⟩)
    linarith
  have hd01 : 0 ≤ d 0 + d 1 := by
    rw [hdisp 0 (by omega), hdisp 1 (by omega)]
    have := three_le_height_add hv01
    push_cast
    linarith
  have hdn1 : d (Fintype.card α - 2) + d (Fintype.card α - 1) ≤ 0 := by
    rw [hdisp (Fintype.card α - 2) (by omega), hdisp (Fintype.card α - 1) (by omega), hc1, hc2]
    have := height_add_le hvn
    linarith
  -- an index of maximal displacement at the left end of a triple, or at its right end
  have hk : ∃ k, k + 2 < Fintype.card α ∧
      ((d k = maxDisp v ∧ |d k| = maxDisp v) ∨
        (d (k + 2) = -maxDisp v ∧ |d (k + 2)| = maxDisp v)) := by
    rcases le_or_gt 0 (d i0.1) with hpos | hneg
    · have hdi : d i0.1 = maxDisp v := by rw [← hi0, abs_of_nonneg hpos]
      by_cases h1 : i0.1 + 2 < Fintype.card α
      · exact ⟨i0.1, h1, Or.inl ⟨hdi, hi0⟩⟩
      · by_cases h2 : i0.1 = Fintype.card α - 2
        · rw [h2] at hdi
          have hb := abs_le.mp (hM (Fintype.card α - 1) (by omega))
          have he : d (Fintype.card α - 1) = -maxDisp v := by linarith
          refine ⟨Fintype.card α - 3, by omega, Or.inr ?_⟩
          have e : Fintype.card α - 3 + 2 = Fintype.card α - 1 := by omega
          rw [e, he, abs_neg, abs_of_nonneg hM0]
          exact ⟨rfl, rfl⟩
        · have h3 : i0.1 = Fintype.card α - 1 := by omega
          rw [h3] at hdi
          have hb := abs_le.mp (hM 0 (by omega))
          have he : d 0 = maxDisp v := by linarith
          refine ⟨0, by omega, Or.inl ⟨he, ?_⟩⟩
          rw [he, abs_of_nonneg hM0]
    · have hdi : d i0.1 = -maxDisp v := by rw [← hi0, abs_of_neg hneg, neg_neg]
      by_cases h1 : 2 ≤ i0.1
      · refine ⟨i0.1 - 2, by omega, Or.inr ?_⟩
        have e : i0.1 - 2 + 2 = i0.1 := by omega
        rw [e]
        exact ⟨hdi, hi0⟩
      · have h0 : i0.1 ≠ 0 := fun h => by
          rw [h] at hneg
          linarith
        have h2 : i0.1 = 1 := by omega
        rw [h2] at hdi
        have hb := abs_le.mp (hM 0 (by omega))
        have he : d 0 = maxDisp v := by linarith
        refine ⟨0, by omega, Or.inl ⟨he, ?_⟩⟩
        rw [he, abs_of_nonneg hM0]
  obtain ⟨k, hk, hcase⟩ := hk
  have hbk := abs_le.mp (hM k (by omega))
  have hbk2 := abs_le.mp (hM (k + 2) hk)
  have hle : d (k + 2) ≤ d k := by
    rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  refine ⟨k, hk, ?_, ?_⟩
  · -- the triple is a BFT triple
    have hne : ∀ i j (hi : i < Fintype.card α) (hj : j < Fintype.card α), i ≠ j →
        v ⟨i, hi⟩ ≠ v ⟨j, hj⟩ :=
      fun i j hi hj hij h => hij (congrArg Fin.val (v.injective h))
    have hxy := hne k (k + 1) (by omega) (by omega) (by omega)
    have hxz := hne k (k + 2) (by omega) hk (by omega)
    have hyz := hne (k + 1) (k + 2) (by omega) hk (by omega)
    have h1 : height (v ⟨k, by omega⟩) ≤ height (v ⟨k + 1, by omega⟩) :=
      hmono (Fin.mk_le_mk.mpr (by omega))
    have h2 : height (v ⟨k + 1, by omega⟩) ≤ height (v ⟨k + 2, hk⟩) :=
      hmono (Fin.mk_le_mk.mpr (by omega))
    have h3 : height (v ⟨k + 2, hk⟩) ≤ height (v ⟨k, by omega⟩) + 2 := by
      have e1 := hdisp k (by omega)
      have e2 := hdisp (k + 2) hk
      push_cast at e1 e2
      linarith
    refine ⟨hxy, hxz, hyz, ?_, h1, h2, h3⟩
    rintro ⟨ixy, ixz, iyz⟩
    have hlxy := lt_of_not_incomp hxy ixy h1
    have hlyz := lt_of_not_incomp hyz iyz h2
    obtain ⟨w, hw⟩ := exists_incomp_of_connected hconn hxy.symm
    have hwx : w ≠ v ⟨k, by omega⟩ := fun h => hw.2 (h ▸ hlxy.le)
    have hwz : w ≠ v ⟨k + 2, hk⟩ := fun h => hw.1 (h ▸ hlyz.le)
    have hwy : w ≠ v ⟨k + 1, by omega⟩ := fun h => hw.ne h.symm
    obtain ⟨L₀, hb1, hb2⟩ := exists_before3 (a := v ⟨k, by omega⟩) (b := w) (c := v ⟨k + 2, hk⟩)
      (fun h => hw.2 (lt_of_le_of_ne h hwx |>.trans hlxy).le)
      (fun h => hw.1 (hlyz.trans (lt_of_le_of_ne h hwz.symm)).le)
      (fun h => lt_irrefl _ ((hlxy.trans hlyz).trans_le h))
    have hgap := height_add_two_lt (x := v ⟨k, by omega⟩) (z := v ⟨k + 2, hk⟩)
      (fun L => by
        have a : (L.1 (v ⟨k, by omega⟩) : ℕ) < L.1 (v ⟨k + 1, by omega⟩) := L.before_of_lt hlxy
        have b : (L.1 (v ⟨k + 1, by omega⟩) : ℕ) < L.1 (v ⟨k + 2, hk⟩) := L.before_of_lt hlyz
        omega)
      ⟨L₀, by
        have a : (L₀.1 (v ⟨k, by omega⟩) : ℕ) < L₀.1 (v ⟨k + 1, by omega⟩) :=
          L₀.before_of_lt hlxy
        have b : (L₀.1 (v ⟨k + 1, by omega⟩) : ℕ) < L₀.1 (v ⟨k + 2, hk⟩) := L₀.before_of_lt hlyz
        have c : (L₀.1 (v ⟨k, by omega⟩) : ℕ) < L₀.1 w := hb1
        have e : (L₀.1 w : ℕ) < L₀.1 (v ⟨k + 2, hk⟩) := hb2
        have f := pos_ne_of_ne L₀ hwy
        omega⟩
    linarith
  · -- the displacement of an endpoint is maximal
    rw [hd k (by omega), hd (k + 2) hk]
    refine le_antisymm (max_le (hM k (by omega)) (hM (k + 2) hk)) ?_
    rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
    · exact h ▸ le_max_left _ _
    · exact h ▸ le_max_right _ _

end PosetSharedMiddle
