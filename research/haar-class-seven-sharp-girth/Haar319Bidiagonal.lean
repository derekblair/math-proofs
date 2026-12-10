import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Algebraic target of the packed triangular port update. This module uses
actual matrix multiplication; the packed-loop correspondence is separate. -/
namespace Haar319Matrix

variable {R : Type} [Ring R] {n : Nat}

def bidiag (w : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i j => if i = j then 1 else if i.val+1 = j.val then w j else 0

theorem bidiag_first (w : Fin (n+1) → R) (i : Fin (n+1)) :
    bidiag w i 0 = if i = 0 then 1 else 0 := by
  simp [bidiag]

theorem bidiag_succ (w : Fin (n+1) → R) (i : Fin (n+1)) (j : Fin n) :
    bidiag w i j.succ =
      (if i = j.succ then 1 else 0) + (if i = j.castSucc then w j.succ else 0) := by
  have eq : i.val+1 = j.succ.val ↔ i = j.castSucc := by
    simp only [Fin.val_succ]
    constructor
    · intro h; apply Fin.ext; simpa using h
    · intro h; subst i; rfl
  by_cases h : i = j.succ
  · have ne : i ≠ j.castSucc := by
      intro he
      have ev := congrArg Fin.val (h.symm.trans he)
      simp at ev
    simp only [bidiag, ite_eq_left h, ite_eq_right ne, add_zero]
  · simp only [bidiag, ite_eq_right h, zero_add, eq]

theorem right_first (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (w : Fin (n+1) → R) (i : Fin (n+1)) :
    (A * bidiag w) i 0 = A i 0 := by
  rw [Matrix.mul_apply]
  simp_rw [bidiag_first, mul_ite, mul_one, mul_zero]
  simp

theorem right_succ (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (w : Fin (n+1) → R) (i : Fin (n+1)) (j : Fin n) :
    (A * bidiag w) i j.succ = A i j.succ + A i j.castSucc * w j.succ := by
  rw [Matrix.mul_apply]
  simp_rw [bidiag_succ, mul_add, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib]
  simp

/-- A computed inverse step can be verified without interpreting its closed
form inverse: check one subtraction recurrence per row and column. -/
theorem right_inverse_iff (A B : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (w : Fin (n+1) → R) :
    B * bidiag w = A ↔
      (∀ i, B i 0 = A i 0) ∧
      (∀ i (j : Fin n), B i j.succ = A i j.succ - B i j.castSucc * w j.succ) := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← right_first B w i, h]
    · intro i j
      apply eq_sub_of_add_eq
      rw [← right_succ B w i j, h]
  · rintro ⟨h0,hs⟩
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa only [right_first] using h0 i
    · exact (right_succ B w i k).trans (by rw [hs, sub_add_cancel])

theorem bidiag_right_inj (w : Fin (n+1) → R) :
    Function.Injective (fun A : Matrix (Fin (n+1)) (Fin (n+1)) R => A * bidiag w) := by
  intro A B eq
  ext i j
  induction j using Fin.induction with
  | zero =>
    have h := congrFun (congrFun eq i) (0 : Fin (n+1))
    simpa only [right_first] using h
  | succ k ih =>
    have h := congrFun (congrFun eq i) k.succ
    simp only [right_succ, ih] at h
    exact add_right_cancel h

/-- The left-triangular recurrence computes the solution row by row. -/
def rightSolve (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (w : Fin (n+1) → R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i => Fin.induction (A i 0) (fun j b => A i j.succ - b * w j.succ)

theorem rightSolve_spec (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (w : Fin (n+1) → R) :
    rightSolve A w * bidiag w = A := by
  apply (right_inverse_iff A (rightSolve A w) w).mpr
  constructor
  · intro i; simp [rightSolve]
  · intro i j; simp [rightSolve]

def bidiagUnit (w : Fin (n+1) → R) : (Matrix (Fin (n+1)) (Fin (n+1)) R)ˣ where
  val := bidiag w
  inv := rightSolve 1 w
  inv_val := rightSolve_spec 1 w
  val_inv := by
    apply bidiag_right_inj w
    change (bidiag w * rightSolve 1 w) * bidiag w = 1 * bidiag w
    rw [mul_assoc, rightSolve_spec, mul_one, one_mul]

#print axioms bidiagUnit

#print axioms right_succ
#print axioms right_inverse_iff
end Haar319Matrix
