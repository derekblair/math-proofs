import Lean
def signedPair (t : Int × Bool × Bool) : Int :=
  if t.2.1 = t.2.2 then t.1 else -t.1
def cutPair (t : Int × Bool × Bool) : Int :=
  if t.2.1 = t.2.2 then 0 else t.1
theorem twiceSumSigned (l : List (Int × Bool × Bool)) :
    2 * (l.map signedPair).sum =
      2 * (l.map Prod.fst).sum - 4 * (l.map cutPair).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases h : a.2.1 = a.2.2
    · simp only [signedPair, cutPair, if_pos h]
      omega
    · simp only [signedPair, cutPair, if_neg h]
      omega
#print axioms twiceSumSigned
