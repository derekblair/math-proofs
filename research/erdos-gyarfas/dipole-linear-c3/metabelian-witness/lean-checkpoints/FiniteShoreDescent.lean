prelude
import Init.WF
import Init.Data.Nat.Lemmas

/-! Arithmetic and well-founded recursion for the outer Schreier descent.
The presentation and cardinal values are supplied by the geometric construction. -/
namespace MetabelianShore

theorem contracted_shore_lt {b f s n : Nat}
    (hB : 1 < b) (hF : 0 < f) (hS : s ≤ f) (hN : n = b*f) : s < n := by
  have h := Nat.mul_lt_mul_of_pos_right hB hF
  rw [Nat.one_mul] at h
  rw [hN]
  exact Nat.lt_of_le_of_lt hS h

theorem all_of_local_transfer {X : Type} (size : X → Nat) (good : X → Prop)
    (step : ∀ x, good x ∨ ∃ (b f : Nat) (y : X),
      1 < b ∧ 0 < f ∧ size y ≤ f ∧ size x = b*f ∧ (good y → good x)) :
    ∀ x, good x := by
  have all : ∀ n : Nat, ∀ x, size x = n → good x := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro x hx
      rcases step x with hit | ⟨b, f, y, hb, hf, hy, hn, lift⟩
      · exact hit
      · have hsize : size y < n := hx ▸ contracted_shore_lt hb hf hy hn
        exact lift (smaller (size y) hsize y rfl)
  intro x
  exact all (size x) x rfl

theorem finite_chain_length {X : Type} (size : X → Nat) (path : Nat → X)
    (n : Nat) (step : ∀ j < n, size (path (j+1)) < size (path j)) :
    size (path n) + n ≤ size (path 0) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := ih (fun j hj => step j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have t := Nat.succ_le_of_lt (step n (Nat.lt_succ_self n))
    exact Nat.le_trans
      (by simpa only [Nat.succ_add, Nat.add_succ] using Nat.add_le_add_right t n) h

#print axioms contracted_shore_lt
#print axioms all_of_local_transfer
#print axioms finite_chain_length

end MetabelianShore
