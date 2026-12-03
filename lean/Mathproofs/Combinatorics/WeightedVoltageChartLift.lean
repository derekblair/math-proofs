import Mathlib

/-! Correctness of recovering a graph embedding from sheet-offset equations and
noncollision checks. No finite chart coverage assertion is made here. -/

namespace Mathproofs.WeightedVoltageChartLift

open scoped BigOperators

variable {A V F : Type*} [AddCommGroup F]

/-- The graph relation on a voltage lift, with the given edge orientation. -/
def liftAdj (adj : V → V → Prop) (edgeVoltage : V → V → F) :
    (V × F) → (V × F) → Prop :=
  fun x y => adj x.1 y.1 ∧ y.2 = x.2 + edgeVoltage x.1 y.1

/-- Distinct chart names can share a projection, but not a projected vertex and sheet. -/
theorem liftChart (proj : A → V) (sheet : A → F)
    (chartAdj : A → A → Prop) (adj : V → V → Prop) (edgeVoltage : V → V → F)
    (hsep : ∀ x y, x ≠ y → proj x = proj y → sheet x ≠ sheet y)
    (hedge : ∀ x y, chartAdj x y →
      adj (proj x) (proj y) ∧ sheet y = sheet x + edgeVoltage (proj x) (proj y)) :
    ∃ e : A → V × F, Function.Injective e ∧
      ∀ x y, chartAdj x y → liftAdj adj edgeVoltage (e x) (e y) := by
  refine ⟨fun x => (proj x, sheet x), ?_, ?_⟩
  · intro x y he
    by_contra hn
    exact hsep x y hn (congrArg Prod.fst he) (congrArg Prod.snd he)
  · intro x y H
    exact hedge x y H

section Linear

variable {R : Type*} [CommRing R] {d : Nat}

def evaluate (row voltage : Fin d → R) : R :=
  ∑ i, row i * voltage i

theorem evaluate_sub (a b v : Fin d → R) :
    evaluate (fun i => a i - b i) v = evaluate a v - evaluate b v := by
  simp [evaluate, sub_mul, Finset.sum_sub_distrib]

theorem evaluates_separately
    (rows : A → Fin d → R) (v : Fin d → R) (x y : A)
    (h : evaluate (fun i => rows x i - rows y i) v ≠ 0) :
    evaluate (rows x) v ≠ evaluate (rows y) v := by
  intro he
  apply h
  rw [evaluate_sub, he, sub_self]

/-- Certificate conditions can be checked as homogeneous equations and inequations
on rows before applying the graph embedding theorem. -/
theorem liftLinearChart (proj : A → V) (rows : A → Fin d → R)
    (v : Fin d → R) (chartAdj : A → A → Prop) (adj : V → V → Prop)
    (edgeVoltage : V → V → R)
    (hsep : ∀ x y, x ≠ y → proj x = proj y →
      evaluate (fun i => rows x i - rows y i) v ≠ 0)
    (hedge : ∀ x y, chartAdj x y →
      adj (proj x) (proj y) ∧
        evaluate (fun i => rows y i - rows x i) v = edgeVoltage (proj x) (proj y)) :
    ∃ e : A → V × R, Function.Injective e ∧
      ∀ x y, chartAdj x y → liftAdj adj edgeVoltage (e x) (e y) := by
  apply liftChart proj (fun x => evaluate (rows x) v) chartAdj adj edgeVoltage
  · intro x y hne hp
    exact evaluates_separately rows v x y (hsep x y hne hp)
  · intro x y H
    obtain ⟨g, e⟩ := hedge x y H
    rw [evaluate_sub] at e
    exact ⟨g, by simpa [add_comm] using sub_eq_iff_eq_add.mp e⟩

end Linear

#print axioms liftChart
#print axioms evaluate_sub
#print axioms liftLinearChart

end Mathproofs.WeightedVoltageChartLift
