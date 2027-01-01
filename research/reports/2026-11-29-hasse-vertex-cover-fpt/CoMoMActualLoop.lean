import CoMoMActualStep
import Mathlib.RingTheory.MvPowerSeries.Rename

set_option linter.unusedSectionVars false

namespace CoMoMActualLoop

open CoMoMActualStep CoMoMSquareSystem
open Finsupp VertexCoverMoments MvPowerSeries
open scoped BigOperators

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

abbrev emb : I ↪ Coord I := Function.Embedding.inl

private theorem active_not_in_range (u : Unit) :
    (Sum.inr u : Coord I) ∉ Set.range (emb (I := I)) := by simp [emb]

theorem kill_linear (D : K → Coord I → ℚ) (k : K) :
    killCompl emb (linear D k) = linear (inactiveD D) k := by
  unfold linear
  rw [map_sum, Fintype.sum_sum_type]
  have h (i : I) : killCompl emb (C (D k (Sum.inl i)) * X (Sum.inl i)) =
      C (inactiveD D k i) * X i := by
    rw [map_mul, killCompl_C]
    exact congrArg _ (killCompl_X (e := emb) i)
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  simp [map_mul, killCompl_X_eq_zero (active_not_in_range _)]

theorem kill_factor (D : K → Coord I → ℚ) (k : K) :
    killCompl emb (factor D k) = factor (inactiveD D) k := by
  have h : constantCoeff (1 - linear D k) ≠ 0 := by simp [linear]
  have h' : constantCoeff (1 - linear (inactiveD D) k) ≠ 0 := by simp [linear]
  have eq := MvPowerSeries.inv_mul_cancel (1 - linear D k) h
  have mapped := congrArg (fun p : Series (Coord I) => (killCompl emb) p) eq
  simp only [map_mul, map_sub, map_one, kill_linear] at mapped
  exact ((MvPowerSeries.inv_eq_iff_mul_eq_one h').2 mapped).symm

theorem kill_moments (D : K → Coord I → ℚ) (m : K → ℕ) :
    killCompl emb (moments D m) = moments (inactiveD D) m := by
  simp [moments, map_prod, map_pow, kill_factor]

/-- Inactive signed population after subtracting a fixed inactive offset. -/
noncomputable def inactiveTarget (N : I → ℤ) (a : I → ℕ) : I →₀ ℤ :=
  equivFunOnFinite.symm (fun i => N i - (a i : ℤ))

@[simp] theorem inactiveTarget_apply (N : I → ℤ) (a : I → ℕ) (i : I) :
    inactiveTarget N a i = N i - (a i : ℤ) := by simp [inactiveTarget]

private theorem target_zero_natPop (N : I → ℤ) (a : I → ℕ) :
    natPop (target N 0 a) = embDomain emb (natPop (inactiveTarget N a)) := by
  ext p
  cases p with
  | inl i =>
    rw [show (Sum.inl i : Coord I) = emb i by rfl, embDomain_apply_self]
    change (target N 0 a (Sum.inl i)).toNat = (inactiveTarget N a i).toNat
    rw [target_inactive, inactiveTarget_apply]
  | inr u =>
    rw [embDomain_of_notMem_range _ _ _ (active_not_in_range u)]
    cases u
    change (target N 0 a (Sum.inr ())).toNat = 0
    rw [target_active N 0 a ()]
    rfl

/-- Setting the active exponent to zero restricts to the smaller type
alphabet, also for inactive offsets that overshoot and give signed zero. -/
theorem signed_specialize_zero (D : K → Coord I → ℚ) (m : K → ℕ)
    (N : I → ℤ) (a : I → ℕ) :
    signedG D m (target N 0 a) = signedG (inactiveD D) m (inactiveTarget N a) := by
  by_cases h : ∀ i, 0 ≤ inactiveTarget N a i
  · have h' : ∀ p, 0 ≤ target N 0 a p := by
      intro p
      cases p with
      | inl i => simpa using h i
      | inr u => cases u; simp [target]
    rw [signedG_at_nonneg _ _ _ h, signedG_at_nonneg _ _ _ h',
      target_zero_natPop]
    change coeff (embDomain emb (natPop (inactiveTarget N a))) (moments D m) =
      coeff (natPop (inactiveTarget N a)) (moments (inactiveD D) m)
    rw [← coeff_killCompl, kill_moments]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h' : target N 0 a (Sum.inl i) < 0 := by simpa using hi
    rw [signedG_negative _ _ _ h', signedG_negative _ _ _ hi]


/-- Initialization is a genuine smaller-alphabet evaluation, not an input
postulated to equal the desired coefficient array. -/
noncomputable def baseArray (D : K → Coord I → ℚ) (m : K → ℕ)
    (N : I → ℤ) (u : Unknown I K) : ℚ :=
  signedG (inactiveD D) (bump m u.1) (inactiveTarget N u.2.val)

theorem baseArray_exact (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ) :
    baseArray D m N = repArray D m N 0 := by
  funext u
  exact (signed_specialize_zero D (bump m u.1) N u.2.val).symm

/-- Iterate the square active step with one fixed operator and the
level-dependent inhomogeneous rows. -/
noncomputable def activeRun (D : K → Coord I → ℚ) (m : K → ℕ)
    (N : I → ℤ) : ℕ → (Unknown I K → ℚ)
  | 0 => baseArray D m N
  | s + 1 => exactArraySolve (inactiveD D) (fun k => (m k : ℚ))
      (activeRhs D m N s (activeRun D m N s))

theorem active_divisor_positive (s : ℕ) : 0 < (s : ℚ) + 1 := by positivity

/-- After any number of iterations the entire replicate/offset array
is the actual signed coefficient array. -/
theorem activeRun_exact (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ)
    (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset I, T.Nonempty → T.card ≤ Fintype.card K →
      CoMoMIndexAdapter.LocalMinors (inactiveD D) T) (s : ℕ) :
    activeRun D m N s = repArray D m N s := by
  induction s with
  | zero => exact baseArray_exact D m N
  | succ s ih =>
    rw [activeRun, ih]
    exact solve_actual_step D m N s hm hminor

/-- Unreplicated output likewise has a specialized branch at zero. At
every positive level it uses only the preceding replicate array and divides
by its positive successor; no zero-active formula is invoked. -/
noncomputable def activeValue (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ) :
    ℕ → OffsetLE I (Fintype.card K) → ℚ
  | 0, a => signedG (inactiveD D) m (inactiveTarget N a.val)
  | s + 1, a => oldBase D m s (activeRun D m N s) a

theorem activeValue_exact (D : K → Coord I → ℚ) (m : K → ℕ) (N : I → ℤ)
    (hm : ∀ k, m k ≠ 0)
    (hminor : ∀ T : Finset I, T.Nonempty → T.card ≤ Fintype.card K →
      CoMoMIndexAdapter.LocalMinors (inactiveD D) T)
    (s : ℕ) (a : OffsetLE I (Fintype.card K)) :
    activeValue D m N s a = signedG D m (target N s a.val) := by
  cases s with
  | zero => exact (signed_specialize_zero D m N a.val).symm
  | succ s =>
    rw [activeValue, activeRun_exact D m N hm hminor]
    exact oldBase_exact D m N s a

#print axioms activeRun_exact
#print axioms activeValue_exact
#print axioms active_divisor_positive
#print axioms signed_specialize_zero
end CoMoMActualLoop
