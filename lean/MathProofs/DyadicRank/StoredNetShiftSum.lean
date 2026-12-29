import MathProofs.DyadicRank.StoredNetShiftPrice

/-! A left fold in reverse order keeps the partial sum in place.
The shift depth increases by only one across the whole list. -/
noncomputable section
namespace DyadicRank.StoredNet.Shift
variable {n p j d : ℕ}

def sum (f : Fin j → Counted n p) : List (Fin j) → Counted n p
  | [] => (StoredPad.empty n p,0)
  | i::is => add (sum f is) (f i)

theorem sum_eq (f : Fin j → Counted n p) (is : List (Fin j)) :
    (sum f is).1 = StoredPad.acc (fun i => (f i).1) is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [sum,add_fst,ih,StoredPad.acc]

theorem sum_bound (f : Fin j → Counted n p) (hf : ∀ i, Bound d (f i)) (is : List (Fin j)) :
    Bound (d+1) (sum f is) := by
  induction is with
  | nil => exact fun _ _ => Nat.zero_le _
  | cons i is ih => exact ih.add (hf i)

end DyadicRank.StoredNet.Shift
