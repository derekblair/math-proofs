import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

namespace TomarPencil

abbrev T := ZMod 3

theorem triple_test : ∀ a b c : T, (a≠b ∧ a≠c ∧ b≠c) ↔ (a+b+c=0 ∧ a≠b) := by decide

theorem choice_of_gauge : ∀ (a b c : T), a≠0 → b≠0 →
  ∃ (s d : T), s≠0 ∧ s*b≠0 ∧
    ∀ x t : T, s*(a*x+b*t+c)+d=x+(s*b)*t := by decide

theorem mul_surj_nonzero : ∀ (a : T), a≠0 → ∀ k, ∃ x, a*x=k := by decide

theorem mul_inj_nonzero : ∀ (a : T), a≠0 → ∀ x y, a*x=a*y → x=y := by decide

theorem latin_cells (a b c : T) (ha : a≠0) (hb : b≠0) :
  ((∀ x y : T, ∃ t, y=a*x+b*t+c ∧ ∀ u, y=a*x+b*u+c → u=t) ∧
   (∀ t y : T, ∃ x, y=a*x+b*t+c ∧ ∀ u, y=a*u+b*t+c → u=x)) := by
  constructor
  · intro x y
    obtain ⟨t,ht⟩ := mul_surj_nonzero b hb (y-a*x-c)
    refine ⟨t,by rw [ht]; abel,?_⟩
    intro u hu
    apply mul_inj_nonzero b hb
    calc
      b*u = y-a*x-c := by rw [hu]; abel
      _ = b*t := ht.symm
  · intro t y
    obtain ⟨x,hx⟩ := mul_surj_nonzero a ha (y-b*t-c)
    refine ⟨x,by rw [hx]; abel,?_⟩
    intro u hu
    apply mul_inj_nonzero a ha
    calc
      a*u = y-b*t-c := by rw [hu]; abel
      _ = a*x := hx.symm

#print axioms triple_test
#print axioms choice_of_gauge
#print axioms latin_cells
end TomarPencil
