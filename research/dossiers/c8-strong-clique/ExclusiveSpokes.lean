import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace C8Exclusive

def Strong {V : Type} (R : V → V → Prop) (x y u v : V) : Prop :=
  x = u ∨ x = v ∨ y = u ∨ y = v ∨ R x u ∨ R x v ∨ R y u ∨ R y v

theorem forced_cross {V : Type} {R : V → V → Prop} {x y u v : V}
    (h₁ : x ≠ u) (h₂ : x ≠ v) (h₃ : y ≠ u) (h₄ : y ≠ v)
    (h₅ : ¬ R x u) (h₆ : ¬ R x v) (h₇ : ¬ R y u)
    (hs : Strong R x y u v) : R y v := by
  rcases hs with h | h | h | h | h | h | h | h
  · exact (h₁ h).elim
  · exact (h₂ h).elim
  · exact (h₃ h).elim
  · exact (h₄ h).elim
  · exact (h₅ h).elim
  · exact (h₆ h).elim
  · exact (h₇ h).elim
  · exact h

theorem cycle {V : Type} (R H : V → V → Prop) (v : Fin 8 → V)
    (inj : Function.Injective v)
    (sub : ∀ ⦃x y⦄, H x y → R x y)
    (symm : ∀ ⦃x y⦄, R x y → R y x)
    (strong : ∀ ⦃x y z w⦄, H x y → H z w → Strong R x y z w)
    (hc : ¬ R (v 0) (v 3))
    (ha : ∀ j : Fin 8, j = 1 ∨ j = 5 ∨ j = 7 → H (v 0) (v j) ∧ ¬ R (v j) (v 3))
    (hb : ∀ j : Fin 8, j = 2 ∨ j = 4 ∨ j = 6 → H (v 3) (v j) ∧ ¬ R (v 0) (v j)) :
    ∀ i : Fin 8, R (v i) (v (i + 1)) := by
  have cross (a b : Fin 8) (pa : a = 1 ∨ a = 5 ∨ a = 7)
      (pb : b = 2 ∨ b = 4 ∨ b = 6) : R (v a) (v b) := by
    have hne₁ : (0 : Fin 8) ≠ 3 := by decide
    have hne₂ : (0 : Fin 8) ≠ b := by rcases pb with rfl | rfl | rfl <;> decide
    have hne₃ : a ≠ (3 : Fin 8) := by rcases pa with rfl | rfl | rfl <;> decide
    have hne₄ : a ≠ b := by
      rcases pa with rfl | rfl | rfl <;> rcases pb with rfl | rfl | rfl <;> decide
    exact forced_cross (fun h => hne₁ (inj h)) (fun h => hne₂ (inj h))
      (fun h => hne₃ (inj h)) (fun h => hne₄ (inj h)) hc
      (hb b pb).2 (ha a pa).2 (strong (ha a pa).1 (hb b pb).1)
  intro i
  fin_cases i
  · exact sub (ha 1 (Or.inl rfl)).1
  · exact cross 1 2 (Or.inl rfl) (Or.inl rfl)
  · exact symm (sub (hb 2 (Or.inl rfl)).1)
  · exact sub (hb 4 (Or.inr (Or.inl rfl))).1
  · exact symm (cross 5 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)))
  · exact cross 5 6 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  · exact symm (cross 7 6 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))
  · exact symm (sub (ha 7 (Or.inr (Or.inr rfl))).1)

theorem ambient_cycle {V : Type} (G : SimpleGraph V) (v : Fin 8 → V)
    (inj : Function.Injective v) (hv : ∀ i : Fin 8, G.Adj (v i) (v (i + 1))) :
    ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 8 := by
  apply (SimpleGraph.cycleGraph_isContained_iff (by decide : 2 < 8)).mp
  refine ⟨⟨v, ?_⟩, inj⟩
  intro x y h
  rcases SimpleGraph.cycleGraph_adj.mp h with h | h
  · have e : x = y + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact (hv y).symm
  · have e : y = x + 1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    rw [e]
    exact hv x

end C8Exclusive

#print axioms C8Exclusive.forced_cross
#print axioms C8Exclusive.cycle
#print axioms C8Exclusive.ambient_cycle
