import Lean
namespace ParityCertificate
def tally {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum
theorem tally_add {α : Type} (xs : List α) (f g : α → Nat) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    simp [tally, List.sum_cons] at *
    omega
theorem tally_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    tally xs (fun x => tally ys (f x)) = tally ys (fun y => tally xs (fun x => f x y)) := by
  induction ys with
  | nil =>
    have h : tally xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons a t ih => simpa [tally] using ih
    simpa [tally] using h
  | cons y ys ih =>
    have h : (fun x => tally (y::ys) (f x)) =
        (fun x => f x y + tally ys (f x)) := by
      funext x
      simp [tally]
    rw [h, tally_add, ih]
    simp [tally, List.sum_cons]
theorem tally_even {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x % 2 = 0) : tally xs f % 2 = 0 := by
  induction xs with
  | nil => simp [tally]
  | cons a t ih =>
    have ha := h a (List.mem_cons_self)
    have ht : ∀ x ∈ t, f x % 2 = 0 := by
      intro x hx
      exact h x (List.mem_cons_of_mem _ hx)
    have hg := ih ht
    simp [tally] at *
    omega
theorem tally_sameParity {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x % 2 = g x % 2) :
    tally xs f % 2 = tally xs g % 2 := by
  induction xs with
  | nil => simp [tally]
  | cons a t ih =>
    have ha := h a (List.mem_cons_self)
    have ht : ∀ x ∈ t, f x % 2 = g x % 2 := by
      intro x hx
      exact h x (List.mem_cons_of_mem _ hx)
    have hg := ih ht
    simp [tally] at *
    omega
theorem rejects {α β : Type} (rows : List α) (columns : List β) (entry : α → β → Nat)
    (rhs : α → Nat)
    (columnsEven : ∀ c ∈ columns, tally rows (fun r => entry r c) % 2 = 0)
    (rhsOdd : tally rows rhs % 2 = 1)
    (evaluates : ∀ r ∈ rows, tally columns (entry r) % 2 = rhs r % 2) : False := by
  have E := tally_even columns (fun c => tally rows (fun r => entry r c)) columnsEven
  have H := tally_sameParity rows (fun r => tally columns (entry r)) rhs evaluates
  rw [tally_swap] at H
  omega
#print axioms rejects
end ParityCertificate
