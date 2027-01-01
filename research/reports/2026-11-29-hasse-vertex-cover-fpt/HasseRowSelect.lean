import HasseActionEvents

/-! Locate an occurrence by its zero-based rank among matching
instructions. In contrast to issuing every match, a whole band
contributes either its length or zero to the search. -/
namespace HasseCounting.Stack.Replay.Batch

def occurrences (z base : ℕ) (xs : List ℕ) := marked (· == z) base xs

theorem occurrences_append (z base : ℕ) (xs ys : List ℕ) :
    occurrences z base (xs ++ ys) =
      occurrences z base xs ++ occurrences z (base+xs.length) ys :=
  marked_append _ _ _ _

theorem occurrences_length (z base : ℕ) (xs : List ℕ) :
    (occurrences z base xs).length = (xs.filter (· == z)).length := by
  unfold occurrences
  induction xs generalizing base with
  | nil => rfl
  | cons a xs ih =>
    rw [marked,List.filter_cons]
    by_cases hit : a = z <;> simp [hit,ih]

private theorem block_size (z base w n : ℕ) :
    (occurrences z base (List.replicate n w)).length = if w = z then n else 0 := by
  unfold occurrences
  induction n generalizing base with
  | zero => simp [marked]
  | succ n ih =>
    rw [List.replicate_succ,marked]
    by_cases hit : w = z
    · subst w
      simp [ih]
    · simp [hit,ih]

private theorem block_at (z base n j : ℕ) (lt : j < n) :
    (occurrences z base (List.replicate n z))[j]? = some (base+j,z) := by
  unfold occurrences
  induction n generalizing base j with
  | zero => omega
  | succ n ih =>
    rw [List.replicate_succ,marked,ite_eq_left (show (z == z) = true by simp)]
    cases j with
    | zero => rfl
    | succ j =>
      rw [List.getElem?_cons_succ,ih (base+1) j (by omega),show base+1+j = base+j.succ by omega]

def selectRow (z i : ℕ) : Row → ℕ → ℕ → Option (ℕ × ℕ)
  | [], _, _ => none
  | b :: bs, base, j =>
    let n := b.1.size i
    let m := if b.2 = z then n else 0
    if j < m then some (base+j,z) else selectRow z i bs (base+n) (j-m)

theorem selectRow_eq (z i : ℕ) (bs : Row) (base j : ℕ) :
    selectRow z i bs base j = (occurrences z base (expand i bs))[j]? := by
  induction bs generalizing base j with
  | nil => rfl
  | cons b bs ih =>
    let n := b.1.size i
    let m := if b.2 = z then n else 0
    have len : (occurrences z base (List.replicate n b.2)).length = m := block_size _ _ _ _
    change _ = (occurrences z base (List.replicate n b.2 ++ expand i bs))[j]?
    rw [occurrences_append,List.length_replicate]
    simp only [selectRow]
    by_cases hit : j < m
    · have fits : j < (occurrences z base (List.replicate n b.2)).length := by rw [len]; exact hit
      rw [ite_eq_left hit,List.getElem?_append_left fits]
      by_cases same : b.2 = z
      · rw [same] at fits ⊢
        rw [block_size,ite_eq_left rfl] at fits
        exact (block_at z base n j fits).symm
      · simp [m,same] at hit
    · have past : (occurrences z base (List.replicate n b.2)).length ≤ j := by
        rw [len]; exact not_lt.mp hit
      rw [ite_eq_right hit,List.getElem?_append_right past,len]
      exact ih _ _

end HasseCounting.Stack.Replay.Batch
