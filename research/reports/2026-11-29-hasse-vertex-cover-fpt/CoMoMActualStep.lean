import VertexCoverMoments
import CoMoMSquareSystem
import Mathlib

set_option linter.unusedSectionVars false

namespace CoMoMActualStep
open Finsupp VertexCoverMoments
open scoped BigOperators

section Signed
variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

noncomputable abbrev natPop (n : J →₀ ℤ) : J →₀ ℕ := n.mapRange Int.toNat rfl

theorem signedG_at_nonneg (D : K → J → ℚ) (m : K → ℕ) (n : J →₀ ℤ)
    (hn : ∀ j, 0 ≤ n j) : signedG D m n = G D m (natPop n) := by
  simp [signedG, hn]

private theorem signedG_prev_bridge (D : K → J → ℚ) (m : K → ℕ)
    (n : J →₀ ℤ) (hn : ∀ j, 0 ≤ n j) (r : J) :
    signedG D m (n - single r 1) = prev D m (natPop n) r := by
  by_cases hp : 0 < n r
  · have hle : (single r 1 : J →₀ ℕ) ≤ natPop n := by
      intro j
      by_cases he : j = r
      · subst j
        simp only [single_eq_same, mapRange_apply]
        omega
      · simp [single_eq_of_ne he]
    have hsub : ∀ j, 0 ≤ (n - single r 1 : J →₀ ℤ) j := by
      intro j
      by_cases he : j = r
      · subst j
        simp only [Finsupp.sub_apply, single_eq_same]
        omega
      · simpa [Finsupp.sub_apply, single_eq_of_ne he] using hn j
    rw [signedG_at_nonneg _ _ _ hsub, prev, ite_eq_left hle]
    congr 1
    ext j
    by_cases he : j = r
    · subst j
      simp only [mapRange_apply, Finsupp.sub_apply, Finsupp.tsub_apply, single_eq_same]
      omega
    · simp [Finsupp.sub_apply, Finsupp.tsub_apply, single_eq_of_ne he]
  · have hz : n r = 0 := by have := hn r; omega
    have hsub : (n - single r 1 : J →₀ ℤ) r < 0 := by simp [Finsupp.sub_apply, hz]
    rw [signedG_negative _ _ _ hsub, prev_zero _ _ _ _]
    simp [hz]

/-- The signed convolution equation is valid everywhere: leaving the
nonnegative orthant makes the coefficient zero. -/
theorem actual_signed_ce (D : K → J → ℚ) (m : K → ℕ) (n : J →₀ ℤ) (k : K) :
    signedG D (bump m k) n =
      signedG D m n + ∑ r, D k r * signedG D (bump m k) (n - single r 1) := by
  by_cases hn : ∀ j, 0 ≤ n j
  · simp only [signedG_at_nonneg _ _ n hn, signedG_prev_bridge _ _ n hn]
    exact ceCoeff _ _ _ _
  · push Not at hn
    obtain ⟨j, hj⟩ := hn
    exact (signedNegativeRecurrences D m n hj k j).1

/-- Signed population equations also hold at zero and negative coordinates;
their proof never divides by the population coordinate. -/
theorem actual_signed_pc (D : K → J → ℚ) (m : K → ℕ) (n : J →₀ ℤ) (r : J) :
    signedG D m n * (n r : ℚ) =
      ∑ k, ((m k : ℚ) * D k r) * signedG D (bump m k) (n - single r 1) := by
  by_cases hn : ∀ j, 0 ≤ n j
  · simp only [signedG_at_nonneg _ _ n hn, signedG_prev_bridge _ _ n hn]
    have hcast : ((natPop n r : ℕ) : ℚ) = (n r : ℚ) := by
      change ((n r).toNat : ℚ) = (n r : ℚ)
      exact_mod_cast Int.toNat_of_nonneg (hn r)
    rw [← hcast]
    exact pcCoeff _ _ _ _
  · push Not at hn
    obtain ⟨j, hj⟩ := hn
    -- No replica index is needed, so this also handles an empty replica type.
    simp [signedG_negative _ _ _ hj, signedG_decrement_negative _ _ _ hj]

end Signed


section ActiveStep
open CoMoMSquareSystem
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

abbrev Coord (I : Type*) := I ⊕ Unit
def active (I : Type*) : Coord I := Sum.inr ()

/-- Fixed inactive targets N, active value s and inactive offset a,
represented as a signed multiindex so an offset may overshoot. -/
noncomputable def target (N : I → ℤ) (s : ℕ) (a : I → ℕ) : Coord I →₀ ℤ :=
  equivFunOnFinite.symm (Sum.elim (fun i => N i - (a i : ℤ)) (fun _ => (s : ℤ)))

@[simp] theorem target_inactive (N : I → ℤ) (s : ℕ) (a : I → ℕ) (i : I) :
    target N s a (Sum.inl i) = N i - (a i : ℤ) := by simp [target]

@[simp] theorem target_active (N : I → ℤ) (s : ℕ) (a : I → ℕ) (_ : Unit) :
    target N s a (Sum.inr ()) = (s : ℤ) := by simp [target]

theorem target_prev_active (N : I → ℤ) (s : ℕ) (a : I → ℕ) :
    target N (s+1) a - single (active I) 1 = target N s a := by
  ext r
  cases r with
  | inl i => simp [active, Finsupp.sub_apply]
  | inr u => cases u; simp [active, Finsupp.sub_apply, target]

theorem target_prev_inactive (N : I → ℤ) (s : ℕ) (a : I → ℕ) (r : I) :
    target N s a - single (Sum.inl r) 1 = target N s (a + CoMoMContraction.e r) := by
  ext j
  cases j with
  | inl i =>
    by_cases h : i = r
    · subst i
      simp [Finsupp.sub_apply, CoMoMContraction.e, sub_sub]
    · simp [Finsupp.sub_apply, CoMoMContraction.e, h]
  | inr u => cases u; simp [Finsupp.sub_apply, target]

abbrev inactiveD (D : K → Coord I → ℚ) : K → I → ℚ := fun k r => D k (Sum.inl r)

noncomputable def repArray (D : K → Coord I → ℚ) (m : K → ℕ)
    (N : I → ℤ) (s : ℕ) (u : Unknown I K) : ℚ :=
  signedG D (bump m u.1) (target N s u.2.val)

/-- The unreplicated coefficient at the new level is derived solely from
the preceding replicated array. The only divisor is the positive successor s+1. -/
noncomputable def oldBase (D : K → Coord I → ℚ) (m : K → ℕ) (s : ℕ)
    (old : Unknown I K → ℚ) (a : OffsetLE I (Fintype.card K)) : ℚ :=
  (∑ k, ((m k : ℚ) * D k (active I)) * old (k,a)) / ((s : ℚ) + 1)

theorem oldBase_exact (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ) (s : ℕ)
    (a : OffsetLE I (Fintype.card K)) :
    oldBase D m s (repArray D m N s) a = signedG D m (target N (s+1) a.val) := by
  have h := actual_signed_pc D m (target N (s+1) a.val) (active I)
  rw [target_prev_active] at h
  have hs : ((target N (s+1) a.val (active I) : ℤ) : ℚ) = (s : ℚ) + 1 := by
    simp [active, target]
  rw [hs] at h
  unfold oldBase repArray
  rw [← h]
  have hne : (s : ℚ) + 1 ≠ 0 := by positivity
  exact mul_div_cancel_right₀ _ hne

/-- Actual inhomogeneous CE/PC rows at the successor active level. -/
noncomputable def activeRhs (D : K → Coord I → ℚ) (m : K → ℕ)
    (N : I → ℤ) (s : ℕ) (old : Unknown I K → ℚ) : Row I K → ℚ
  | Sum.inl (k,a) =>
      oldBase D m s old (liftBelow a) + D k (active I) * old (k,liftBelow a)
  | Sum.inr (r,a) =>
      oldBase D m s old (liftBelow a) * ((N r - (a.val r : ℤ) : ℤ) : ℚ)

theorem actual_step_rows (D : K → Coord I → ℚ) (m : K → ℕ)
    (N : I → ℤ) (s : ℕ) :
    systemOp (inactiveD D) (fun k => (m k : ℚ)) (repArray D m N (s+1)) =
      activeRhs D m N s (repArray D m N s) := by
  funext row
  cases row with
  | inl u =>
    obtain ⟨k,a⟩ := u
    rw [systemOp_ce]
    simp only [activeRhs, oldBase_exact]
    have h := actual_signed_ce D m (target N (s+1) a.val) k
    rw [Fintype.sum_sum_type] at h
    have ha : (Sum.inr (default : Unit) : Coord I) = active I := by rfl
    simp only [Fintype.sum_unique, ha, target_prev_active, target_prev_inactive] at h
    change signedG D (bump m k) (target N (s+1) a.val) -
      (∑ r, D k (Sum.inl r) * signedG D (bump m k)
        (target N (s+1) (a.val + CoMoMContraction.e r))) =
      signedG D m (target N (s+1) a.val) +
        D k (active I) * signedG D (bump m k) (target N s a.val)
    linarith
  | inr u =>
    obtain ⟨r,a⟩ := u
    rw [systemOp_pc]
    simp only [activeRhs, oldBase_exact]
    have h := actual_signed_pc D m (target N (s+1) a.val) (Sum.inl r)
    rw [target_prev_inactive, target_inactive] at h
    exact h.symm


/-- At active zero the active PC is a zero identity; its predecessor
coefficients are zero and there is no attempt to divide by zero. -/
theorem active_zero_predecessor (D : K → Coord I → ℚ) (m : K → ℕ)
    (N : I → ℤ) (a : I → ℕ) (k : K) :
    signedG D (bump m k) (target N 0 a - single (active I) 1) = 0 := by
  apply signedG_negative _ _ _ (j := active I)
  simp [Finsupp.sub_apply, active, target]

theorem active_zero_pc_rhs (D : K → Coord I → ℚ) (m : K → ℕ)
    (N : I → ℤ) (a : I → ℕ) :
    (∑ k, ((m k : ℚ) * D k (active I)) *
      signedG D (bump m k) (target N 0 a - single (active I) 1)) = 0 := by
  simp [active_zero_predecessor]

/-- On the hypotheses of the nonsingularity proof, one exact square solve
of the explicit inhomogeneous RHS returns the actual next replicated array. -/
theorem solve_actual_step (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ) (s : ℕ)
    (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset I, T.Nonempty → T.card ≤ Fintype.card K →
      CoMoMIndexAdapter.LocalMinors (inactiveD D) T) :
    exactArraySolve (inactiveD D) (fun k => (m k : ℚ))
      (activeRhs D m N s (repArray D m N s)) = repArray D m N (s+1) := by
  have hm' : ∀ k, (m k : ℚ) ≠ 0 := by
    intro k
    exact_mod_cast hm k
  apply (systemOp_bijective (inactiveD D) _ hm' hminor).1
  rw [exactArraySolve_correct (inactiveD D) _ hm' hminor, actual_step_rows]

#print axioms active_zero_predecessor
#print axioms solve_actual_step
#print axioms oldBase_exact
#print axioms actual_step_rows
end ActiveStep
#print axioms actual_signed_ce
#print axioms actual_signed_pc
end CoMoMActualStep
