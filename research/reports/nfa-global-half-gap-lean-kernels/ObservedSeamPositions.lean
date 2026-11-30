import LiteralPathTransport
namespace ObservedSeamPositions
open LiteralPathTransport

variable {A Q : Type*}

theorem seam_length (xs : List (List A)) (r : Fin (xs.flatten.length+1) → Q) :
    (observedSeams xs r).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [observedSeams,List.length_cons,ih]

theorem flatten_take_length (xs : List (List A)) (n : ℕ) :
    (xs.take n).flatten.length ≤ xs.flatten.length := by
  have he : (xs.take n).flatten ++ (xs.drop n).flatten = xs.flatten := by
    rw [← List.flatten_append,List.take_append_drop]
  have h := congrArg List.length he
  simp only [List.length_append] at h
  omega

/-- Exact state position observed at end of i-th (zero-based) piece. -/
def seamPos (xs : List (List A)) (i : ℕ) : Fin (xs.flatten.length+1) :=
  ⟨(xs.take (i+1)).flatten.length,Nat.lt_succ_of_le (flatten_take_length xs (i+1))⟩

theorem observed_at (xs : List (List A)) (r : Fin (xs.flatten.length+1)→Q)
    (i : Fin xs.length) :
    (observedSeams xs r)[i.val]'(by rw [seam_length]; exact i.isLt) = r (seamPos xs i.val) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero =>
      have h : leftPos x xs.flatten (Fin.last x.length)=seamPos (x::xs) 0 := by
        apply Fin.ext
        simp [leftPos,seamPos]
      exact congrArg r h
    | succ i =>
      have h := ih (r ∘ rightPos x xs.flatten) i
      have hi : rightPos x xs.flatten (seamPos xs i.val)=seamPos (x::xs) i.succ.val := by
        apply Fin.ext
        simp [rightPos,seamPos,Nat.add_assoc]
      exact h.trans (congrArg r hi)

#print axioms observed_at
end ObservedSeamPositions
