import Mathlib.Tactic

namespace EGEW15Collar

def Dyadic (n : ℕ) : Prop := n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32

def Allowed (j d : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ j ∧ ¬ Dyadic (j+d) ∧ ¬ Dyadic (15+j-d)

def offsets : ℕ → List ℕ
  | 2 => []
  | 3 => [3]
  | 4 => [1,2]
  | 5 => [1,2,5]
  | 6 => [1,3,4,6]
  | 7 => [2,3,4,5,7]
  | 8 => [1,2,3,4,5,6]
  | _ => []

theorem allowed_iff_mem {j d : ℕ} (h₂ : 2 ≤ j) (h₈ : j ≤ 8) :
    Allowed j d ↔ d ∈ offsets j := by
  interval_cases j <;> simp [Allowed, Dyadic, offsets] <;> omega

theorem j2_impossible (d : ℕ) : ¬ Allowed 2 d := by
  rw [allowed_iff_mem (by decide) (by decide)]
  simp [offsets]

theorem j3_exact (d : ℕ) : Allowed 3 d ↔ d = 3 := by
  rw [allowed_iff_mem (by decide) (by decide)]
  simp [offsets]

theorem j4_exact (d : ℕ) : Allowed 4 d ↔ d = 1 ∨ d = 2 := by
  rw [allowed_iff_mem (by decide) (by decide)]
  simp [offsets]

def cyclicDist (x y : Fin 15) : ℕ := min (x-y).val (y-x).val

theorem cyclic_dist_translation (r a b : Fin 15) :
    cyclicDist (r+a) (r+b) = cyclicDist a b := by
  unfold cyclicDist
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]

/-- If two distinct relative feet are each offset by ±3, their separation
along the 15-rim is 6. This contradicts the allowed set for j=4. -/
theorem no_double_three (r a b : Fin 15)
    (ha : a = 3 ∨ a = 12) (hb : b = 3 ∨ b = 12) (hab : a ≠ b) :
    cyclicDist (r+a) (r+b) = 6 ∧ ¬ Allowed 4 (cyclicDist (r+a) (r+b)) := by
  rw [cyclic_dist_translation]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | contradiction | exact ⟨by decide, (show ¬ Allowed 4 6 by rw [j4_exact]; decide)⟩

end EGEW15Collar
