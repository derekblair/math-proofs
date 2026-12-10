import Haar319Bidiagonal
import Mathlib.Algebra.Group.Subgroup.Defs

namespace Haar319Matrix
variable {R : Type} [Ring R] {n : Nat}

abbrev Sq (n : Nat) (R : Type) := Matrix (Fin (n+1)) (Fin (n+1)) R

/-- Unit diagonal and vanishing strictly below the diagonal. -/
def UpperOne (A : Sq n R) : Prop :=
  (∀ i j, j < i → A i j = 0) ∧ ∀ i, A i i = 1

theorem upperOne_one : UpperOne (1 : Sq n R) := by
  constructor
  · intro i j hij
    exact Matrix.one_apply_ne (ne_of_gt hij)
  · intro i; simp

theorem upperOne_mul {A B : Sq n R} (ha : UpperOne A) (hb : UpperOne B) :
    UpperOne (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · rw [ha.1 i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hij (le_of_not_gt hki)
      rw [hb.1 k j hjk, mul_zero]
  · intro i
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · rw [ha.2, hb.2, one_mul]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt|hgt
      · rw [ha.1 i k hlt,zero_mul]
      · rw [hb.1 k i hgt,mul_zero]
    · simp

theorem upperOne_bidiag (w : Fin (n+1) → R) : UpperOne (bidiag w) := by
  constructor
  · intro i j hij
    have h : j.val < i.val := hij
    have ne : i.val+1 ≠ j.val := by omega
    simp only [bidiag, ite_eq_right (ne_of_gt hij), ite_eq_right ne]
  · intro i
    simp [bidiag]

theorem upperOne_rightSolve {A : Sq n R} (ha : UpperOne A) (w : Fin (n+1) → R) :
    UpperOne (rightSolve A w) := by
  have agrees (i j : Fin (n+1)) (hj : j ≤ i) : rightSolve A w i j = A i j := by
    induction j using Fin.induction with
    | zero => simp [rightSolve]
    | succ j ih =>
      have hlt : j.castSucc < i := lt_of_lt_of_le (by simp) hj
      have hw : rightSolve A w i j.castSucc = 0 := (ih hlt.le).trans (ha.1 i _ hlt)
      have hs : rightSolve A w i j.succ = A i j.succ - rightSolve A w i j.castSucc * w j.succ := by
        simp [rightSolve]
      rw [hs, hw, zero_mul, sub_zero]
  exact ⟨fun i j h => (agrees i j h.le).trans (ha.1 i j h), fun i => (agrees i i le_rfl).trans (ha.2 i)⟩

/-- Real unitriangular group inside the matrix units. Keeping both halves
makes inversion closure immediate. -/
def upperUnit : Subgroup ((Sq n R)ˣ) where
  carrier := {u | UpperOne (u : Sq n R) ∧ UpperOne (↑(u⁻¹) : Sq n R)}
  one_mem' := by
    refine ⟨upperOne_one,?_⟩
    rw [inv_one, Units.val_one]
    exact upperOne_one
  mul_mem' := by
    rintro a b ⟨a0,a1⟩ ⟨b0,b1⟩
    exact ⟨upperOne_mul a0 b0, by simpa only [mul_inv_rev, Units.val_mul] using upperOne_mul b1 a1⟩
  inv_mem' := by
    rintro a ⟨a0,a1⟩
    exact ⟨a1, by simpa only [inv_inv] using a0⟩

def upperPort (w : Fin (n+1) → R) : upperUnit (n := n) (R := R) :=
  ⟨bidiagUnit w, upperOne_bidiag w, upperOne_rightSolve upperOne_one w⟩

#print axioms upperUnit
#print axioms upperPort
end Haar319Matrix
