import Mathlib

namespace ObservableRecurrence

variable {V : Type*} [AddCommGroup V] [Module ℤ V]

/-- A small invariant row spans the defect of the observable recurrence. -/
theorem invisible_of_span (A : Module.End ℤ V) (o : V →ₗ[ℤ] ℤ) (r : V)
    (h : (A^4) r = -r - (2:ℤ) • A r + (A^2) r + (2:ℤ) • (A^3) r)
    (h0 : o r = 0) (h1 : o (A r) = 0)
    (h2 : o ((A^2) r) = 0) (h3 : o ((A^3) r) = 0) :
    ∀ n : ℕ, o ((A^n) r) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;>
        first | simpa using h0 | simpa using h1 | simpa using h2 | simpa using h3
    · let k := n-4
      have nk : k+4=n := by dsimp [k]; omega
      have u := congrArg (fun x => o ((A^k) x)) h
      simp only [map_add,map_sub,map_neg,map_zsmul, zsmul_eq_mul, ← Module.End.mul_apply,
        ← pow_add, ← pow_succ] at u
      rw [← nk, u]
      rw [ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega),
        ih (k+3) (by omega)]
      norm_num

/-- Observable eighth-order remainder from the central winding sequence. -/
def recurrenceResidue (A : Module.End ℤ V) (v : V) : V :=
  (A^8) v + v + (2:ℤ) • A v + (3:ℤ) • (A^2) v + (A^3) v -
    (A^4) v - (4:ℤ) • (A^5) v - (2:ℤ) • (A^6) v - (A^7) v

theorem discharge (A : Module.End ℤ V) (o : V →ₗ[ℤ] ℤ) (v : V)
    (h : ∀ n : ℕ, o ((A^n) (recurrenceResidue A v)) = 0) (n : ℕ) :
    o ((A^(n+8)) v) =
    -o ((A^n) v) - 2 * o ((A^(n+1)) v) - 3 * o ((A^(n+2)) v)
     - o ((A^(n+3)) v) + o ((A^(n+4)) v) + 4 * o ((A^(n+5)) v)
      + 2 * o ((A^(n+6)) v) + o ((A^(n+7)) v) := by
  have z := h n
  simp only [recurrenceResidue,map_add,map_sub,map_zsmul,zsmul_eq_mul,
    ← Module.End.mul_apply, ← pow_add, ← pow_succ] at z
  norm_num at z
  linarith

#print axioms invisible_of_span
#print axioms discharge
end ObservableRecurrence
