import Std
namespace DenseInverse

theorem filter_disjoint_capacity {α : Type} (xs : List α) (p q : α → Bool)
    (absent : ∀ a ∈ xs, (p a && q a) = false) :
    (xs.filter p).length + (xs.filter q).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun x hx => absent x (by simp [hx]))
    have head := absent a (by simp)
    cases hp : p a <;> cases hq : q a <;>
      simp [hp,hq] at head ⊢ <;> omega

theorem must_share {α : Type} (xs : List α) (p q : α → Bool)
    (dense : xs.length < (xs.filter p).length + (xs.filter q).length) :
    ∃ a ∈ xs, p a = true ∧ q a = true := by
  classical
  by_cases h : ∃ a ∈ xs, p a = true ∧ q a = true
  · exact h
  · exfalso
    apply Nat.not_lt_of_ge (filter_disjoint_capacity xs p q ?_) dense
    intro a ha
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq]
    exact h ⟨a,ha,hp,hq⟩

theorem physical_256 (p q : Nat → Bool)
    (inv : 240 < ((List.range 256).filter p).length)
    (foe : 16 ≤ ((List.range 256).filter q).length) :
    ∃ a < 256, p a = true ∧ q a = true := by
  have h := must_share (List.range 256) p q (by simp; omega)
  simpa using h

#print axioms physical_256
end DenseInverse
