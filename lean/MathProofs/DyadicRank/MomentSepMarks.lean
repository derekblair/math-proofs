import MathProofs.DyadicRank.MomentSepSearch

/-! A separate temporary mark bank. Each target is already an
address of h bits. Revisit the raw row to clear precisely those
positions which could have been touched, including repetitions. -/
noncomputable section
namespace DyadicRank.MomentSep.Marks
open Batch (bits)
variable {n : ℕ} {a : Array Bool}

def peek (a : Array Bool) (x : Fin n) := a[x.val]?.getD false

def Image (xs : List (Fin n)) (a : Array Bool) :=
  a.size = n ∧ ∀ x : Fin n, peek a x = decide (x ∈ xs)

theorem blank (n : ℕ) : Image ([] : List (Fin n)) (Array.replicate n false) := by
  refine ⟨by simp,fun x => ?_⟩
  simp [peek,Array.getElem?_replicate,x.isLt]

theorem peek_set (ha : a.size = n) (x y : Fin n) (v : Bool) :
    peek (a.setIfInBounds x.val v) y = if y = x then v else peek a y := by
  have hx : x.val < a.size := by rw [ha]; exact x.isLt
  by_cases h : y = x
  · subst y
    simp [peek,Array.getElem?_setIfInBounds,hx]
  · have he : y.val ≠ x.val := fun t => h (Fin.ext t)
    simp [peek,Array.getElem?_setIfInBounds,hx,h,he,Ne.symm he]

theorem mark {xs : List (Fin n)} (ha : Image xs a) (x : Fin n) :
    Image (x :: xs) (a.setIfInBounds x.val true) := by
  refine ⟨by rw [Array.size_setIfInBounds,ha.1],fun y => ?_⟩
  rw [peek_set ha.1,ha.2]
  by_cases h : y = x <;> simp [h]

def clearRow : List (Fin n) → Array Bool → Array Bool × ℕ
  | [], a => (a,0)
  | x :: xs, a =>
    let u := clearRow xs (a.setIfInBounds x.val false)
    (u.1,bits n+2+u.2)

theorem cleared (xs : List (Fin n)) (ha : a.size = n) :
    (clearRow xs a).1.size = n ∧
    (∀ y : Fin n, peek (clearRow xs a).1 y = if y ∈ xs then false else peek a y) ∧
    (clearRow xs a).2 = xs.length*(bits n+2) := by
  induction xs generalizing a with
  | nil => simp [clearRow,ha]
  | cons x xs ih =>
    obtain ⟨hs,hv,hc⟩ := ih (a := a.setIfInBounds x.val false)
      (by rw [Array.size_setIfInBounds,ha])
    simp only [clearRow]
    refine ⟨hs,fun y => ?_,?_⟩
    · rw [hv,peek_set ha,List.mem_cons]
      by_cases h : y ∈ xs <;> simp [h]
    · rw [hc,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem reuse {xs : List (Fin n)} (ha : Image xs a) :
    Image ([] : List (Fin n)) (clearRow xs a).1 := by
  obtain ⟨hs,hv,_⟩ := cleared xs ha.1
  refine ⟨hs,fun y => ?_⟩
  rw [hv,ha.2]
  by_cases h : y ∈ xs <;> simp [h]

end DyadicRank.MomentSep.Marks
