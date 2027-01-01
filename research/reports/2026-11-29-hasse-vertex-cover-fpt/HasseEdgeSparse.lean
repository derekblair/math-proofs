import HasseEdgePolynomials

/-! Sparse polynomial rows. Entries with a repeated index add, so
the soundness proof needs no ordering or uniqueness assumption. -/
namespace HasseCounting.Stack.Pivot
set_option maxHeartbeats 1000000

abbrev Sparse (n : ℕ) := List (Fin n × Coeffs)
variable {n : ℕ}

def atCol (j : Fin n) : Sparse n → Coeffs
  | [] => []
  | (k,p) :: xs => if k = j then plus p (atCol j xs) else atCol j xs

def entry (z : ℤ) (xs : Sparse n) (j : Fin n) := value z (atCol j xs)

theorem entry_cons (z : ℤ) (k : Fin n) (p : Coeffs) (xs : Sparse n) (j : Fin n) :
    entry z ((k,p) :: xs) j = (if k = j then value z p else 0) + entry z xs j := by
  by_cases h : k = j <;> simp [entry, atCol, h, value_plus]

private def put (k : Fin n) (p : Coeffs) : Sparse n → Sparse n
  | [] => [(k,p)]
  | (i,q) :: xs =>
    if k = i then (i,plus p q) :: xs else (i,q) :: put k p xs

private theorem entry_put (z : ℤ) (k : Fin n) (p : Coeffs) (xs : Sparse n) (j : Fin n) :
    entry z (put k p xs) j = (if k = j then value z p else 0) + entry z xs j := by
  induction xs with
  | nil => exact entry_cons z k p [] j
  | cons x xs ih =>
    obtain ⟨i,q⟩ := x
    by_cases hit : k = i
    · subst i
      by_cases h : k = j <;> simp [put, entry_cons, value_plus, h, add_assoc]
    · rw [put, ite_eq_right hit, entry_cons, ih, entry_cons, add_left_comm]

private def addRow (p : Coeffs) (ys : Sparse n) : Sparse n → Sparse n
  | [] => ys
  | (k,q) :: xs => put k (times p q) (addRow p ys xs)

private theorem entry_addRow (z : ℤ) (p : Coeffs) (ys xs : Sparse n) (j : Fin n) :
    entry z (addRow p ys xs) j = value z p * entry z xs j + entry z ys j := by
  induction xs with
  | nil => simp [addRow, entry, atCol, value]
  | cons x xs ih =>
    obtain ⟨k,q⟩ := x
    rw [addRow, entry_put, ih, entry_cons, value_times, mul_add, mul_ite, mul_zero, add_assoc]

def combine (A : Fin n → Sparse n) : Sparse n → Sparse n
  | [] => []
  | (i,p) :: xs => addRow p (combine A xs) (A i)

/-- Project before combining when just one entry is wanted. In
particular, times p [] needs no coefficient arithmetic. -/
def component (A : Fin n → Sparse n) (j : Fin n) : Sparse n → Coeffs
  | [] => []
  | (i,p) :: xs => plus (times p (atCol j (A i))) (component A j xs)

theorem value_component (z : ℤ) (A : Fin n → Sparse n) (j : Fin n) (xs : Sparse n) :
    value z (component A j xs) = entry z (combine A xs) j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,p⟩ := x
    rw [component, value_plus, value_times, ih, combine, entry_addRow]
    rfl

def table (z : ℤ) (A : Fin n → Sparse n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => entry z (A i) j

private theorem entry_combine (z : ℤ) (A : Fin n → Sparse n) (xs : Sparse n) (j : Fin n) :
    entry z (combine A xs) j = ∑ k, entry z xs k * entry z (A k) j := by
  induction xs with
  | nil => simp [combine, entry, atCol, value]
  | cons x xs ih =>
    obtain ⟨i,p⟩ := x
    rw [combine, entry_addRow, ih]
    simp [entry_cons, add_mul, Finset.sum_add_distrib, ite_mul]

theorem table_mul (z : ℤ) (A L : Fin n → Sparse n) :
    table z L * table z A = table z (fun i => combine A (L i)) := by
  ext i j
  rw [Matrix.mul_apply]
  exact (entry_combine z A (L i) j).symm

def clears (keep : Fin n → Prop) [DecidablePred keep] (xs : Sparse n) : Bool :=
  xs.all fun x => decide (keep x.1) || x.2.all (fun a => decide (a = 0))

theorem entry_clear (z : ℤ) (keep : Fin n → Prop) [DecidablePred keep] (xs : Sparse n)
    (ok : clears keep xs = true) (j : Fin n) (h : ¬ keep j) : entry z xs j = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,p⟩ := x
    rw [clears, List.all_cons, Bool.and_eq_true] at ok
    rw [entry_cons, ih ok.2, add_zero]
    by_cases hit : k = j
    · subst k
      have zero := ok.1
      simp only [Bool.or_eq_true, decide_eq_true_eq, h, false_or] at zero
      rw [ite_eq_left rfl]
      exact value_zero z p zero
    · exact ite_eq_right hit

end HasseCounting.Stack.Pivot
