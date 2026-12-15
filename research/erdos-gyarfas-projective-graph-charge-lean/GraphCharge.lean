import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators Classical

namespace CapFreeEG

variable {V : Type*} [Fintype V]

noncomputable def vertexCharge (base : V → ℤ) (price : V → V → ℤ) (v : V) : ℤ :=
  base v + ∑ w, price v w

omit [Fintype V] in
/-- The ordered internal incidences cancel, including the vacuous diagonal. -/
theorem skewSumCancel (Q : Finset V) (price : V → V → ℤ)
    (hskew : ∀ u v, price u v = -price v u) :
    (∑ u ∈ Q, ∑ v ∈ Q, price u v) = 0 := by
  have h : (∑ u ∈ Q, ∑ v ∈ Q, price u v) = -(∑ u ∈ Q, ∑ v ∈ Q, price u v) := by
    calc
      (∑ u ∈ Q, ∑ v ∈ Q, price u v) = ∑ u ∈ Q, ∑ v ∈ Q, -price v u := by
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        exact hskew u v
      _ = -(∑ u ∈ Q, ∑ v ∈ Q, price v u) := by
        simp only [Finset.sum_neg_distrib]
      _ = _ := by rw [Finset.sum_comm]
  omega

/-- Discrete skew-charge boundary formula; no price on internal incidences survives. -/
theorem chargeBoundary (Q : Finset V) (base : V → ℤ) (price : V → V → ℤ)
    (hskew : ∀ u v, price u v = -price v u) :
    (∑ u ∈ Q, vertexCharge base price u) =
      (∑ u ∈ Q, base u) + ∑ u ∈ Q, ∑ v ∈ Qᶜ, price u v := by
  classical
  have hpart (u : V) : (∑ v ∈ Q, price u v) +
      (∑ v ∈ Qᶜ, price u v) = ∑ v, price u v := Finset.sum_add_sum_compl Q _
  simp only [vertexCharge, ← hpart, Finset.sum_add_distrib, skewSumCancel Q price hskew,
    zero_add]

/-- Assign an upper allowance to every boundary edge. The hypothesis that each
positive outside vertex touches Q lets its charge be moved into those allowances. -/
theorem graphBoundaryBudget (G : SimpleGraph V) (Q : Finset V)
    (base budget : V → ℤ) (price : V → V → ℤ)
    (hskew : ∀ u v, price u v = -price v u)
    (hsupp : ∀ u v, ¬ G.Adj u v → price u v = 0)
    (hcover : ∀ v ∈ Qᶜ, 0 < vertexCharge base price v → ∃ u ∈ Q, G.Adj u v)
    (hbudget : ∀ u ∈ Q, ∀ v ∈ Qᶜ, G.Adj u v →
      price u v + max 0 (vertexCharge base price v) ≤ budget u) :
    (∑ u ∈ Q, vertexCharge base price u) + (∑ v ∈ Qᶜ, max 0 (vertexCharge base price v))
      ≤ ∑ u ∈ Q, (base u + ((Finset.filter (G.Adj u) Qᶜ).card : ℤ) * budget u) := by
  classical
  let p (v : V) : ℤ := max 0 (vertexCharge base price v)
  let cost (u v : V) : ℤ := if G.Adj u v then p v else 0
  have hc (v : V) (hv : v ∈ Qᶜ) : p v ≤ ∑ u ∈ Q, cost u v := by
    have hn (u : V) : 0 ≤ cost u v := by unfold cost p; split <;> simp
    by_cases hh : 0 < vertexCharge base price v
    · obtain ⟨u, hu, huv⟩ := hcover v hv hh
      have hle := Finset.single_le_sum (fun w _ => hn w) hu
      simpa only [cost, if_pos huv] using hle
    · have hp : p v = 0 := max_eq_left (le_of_not_gt hh)
      rw [hp]
      exact Finset.sum_nonneg (fun u _ => hn u)
  have hb (u : V) (hu : u ∈ Q) : (∑ v ∈ Qᶜ, (price u v + cost u v)) ≤
      ((Finset.filter (G.Adj u) Qᶜ).card : ℤ) * budget u := by
    calc
      _ ≤ ∑ v ∈ Qᶜ, (if G.Adj u v then budget u else 0) := by
        apply Finset.sum_le_sum
        intro v hv
        by_cases huv : G.Adj u v
        · simpa only [cost, if_pos huv, p] using hbudget u hu v hv huv
        · simp [cost, huv, hsupp u v huv]
      _ = _ := by rw [← Finset.sum_filter]; simp
  calc
    _ = (∑ u ∈ Q, base u) + (∑ u ∈ Q, ∑ v ∈ Qᶜ, price u v) +
        ∑ v ∈ Qᶜ, p v := by rw [chargeBoundary Q base price hskew]
    _ ≤ (∑ u ∈ Q, base u) + (∑ u ∈ Q, ∑ v ∈ Qᶜ, price u v) +
        ∑ v ∈ Qᶜ, ∑ u ∈ Q, cost u v := by
      exact add_le_add_right (Finset.sum_le_sum hc) _
    _ = ∑ u ∈ Q, (base u + ∑ v ∈ Qᶜ, (price u v + cost u v)) := by
      rw [Finset.sum_comm (s := Qᶜ) (t := Q)]
      simp only [Finset.sum_add_distrib, add_assoc]
    _ ≤ _ := Finset.sum_le_sum (fun u hu => add_le_add_right (hb u hu) _)

/-- Keep the charge of one distinguished nonpositive outsider instead of
throwing it away with all other negative charges. -/
theorem graphBudgetWithException (G : SimpleGraph V) (Q : Finset V)
    (base budget : V → ℤ) (price : V → V → ℤ)
    (hskew : ∀ u v, price u v = -price v u)
    (hsupp : ∀ u v, ¬ G.Adj u v → price u v = 0)
    (hcover : ∀ v ∈ Qᶜ, 0 < vertexCharge base price v → ∃ u ∈ Q, G.Adj u v)
    (hbudget : ∀ u ∈ Q, ∀ v ∈ Qᶜ, G.Adj u v →
      price u v + max 0 (vertexCharge base price v) ≤ budget u)
    (x : V) (hx : x ∉ Q) (hxneg : vertexCharge base price x ≤ 0) :
    (∑ v, vertexCharge base price v) ≤
      (∑ u ∈ Q, (base u + ((Finset.filter (G.Adj u) Qᶜ).card : ℤ) * budget u))
        + vertexCharge base price x := by
  classical
  have hx' : x ∈ Qᶜ := Finset.mem_compl.mpr hx
  have hsum : (∑ v ∈ Qᶜ, vertexCharge base price v) ≤
      (∑ v ∈ Qᶜ, max 0 (vertexCharge base price v)) + vertexCharge base price x := by
    rw [← Finset.sum_erase_add _ _ hx', ← Finset.sum_erase_add
      (s := Qᶜ) (f := fun v => max 0 (vertexCharge base price v)) hx',
      max_eq_left hxneg, add_zero]
    exact add_le_add_left (Finset.sum_le_sum fun _ _ => le_max_right _ _) _
  have hin : (∑ v ∈ Q, vertexCharge base price v) +
      (∑ v ∈ Qᶜ, vertexCharge base price v) = ∑ v, vertexCharge base price v :=
    Finset.sum_add_sum_compl Q _
  rw [← hin]
  exact (add_le_add_right hsum _).trans (by
    rw [← add_assoc]
    exact add_le_add_left (graphBoundaryBudget G Q base budget price hskew hsupp hcover hbudget) _)

/-- The last numerical step with local vertex and triangle budgets supplied as
hypotheses. The cover and local bounds must come from topology, wheels,
and charge inequalities, not from this theorem. -/
theorem degreeCapFromGraphBudget (G : SimpleGraph V) (Q : Finset V)
    (base budget : V → ℤ) (price : V → V → ℤ)
    (hskew : ∀ u v, price u v = -price v u)
    (hsupp : ∀ u v, ¬ G.Adj u v → price u v = 0)
    (hcover : ∀ v ∈ Qᶜ, 0 < vertexCharge base price v → ∃ u ∈ Q, G.Adj u v)
    (hbudget : ∀ u ∈ Q, ∀ v ∈ Qᶜ, G.Adj u v →
      price u v + max 0 (vertexCharge base price v) ≤ budget u)
    (hcard : Q.card = 3)
    (hlocal : ∀ u ∈ Q,
      base u + ((Finset.filter (G.Adj u) Qᶜ).card : ℤ) * budget u ≤ 544)
    (hglobal : (∑ v, vertexCharge base price v) = 984)
    (x : V) (hx : x ∉ Q) (d : ℤ) (hd : 9 ≤ d)
    (hxupper : vertexCharge base price x ≤ 984 - 110*d) : d ≤ 14 := by
  have hn : vertexCharge base price x ≤ 0 := by omega
  have hs := graphBudgetWithException G Q base budget price hskew hsupp hcover hbudget x hx hn
  have hloc : (∑ u ∈ Q, (base u + ((Finset.filter (G.Adj u) Qᶜ).card : ℤ) * budget u))
      ≤ 1632 := by
    calc
      _ ≤ ∑ _u ∈ Q, (544 : ℤ) := Finset.sum_le_sum hlocal
      _ = 1632 := by simp [hcard]
  omega

/-- The interior of a triangulated disk has the stated Euler base charge.
If a price costs at most the Euler allowance per boundary edge, its total
interior charge is nonnegative. The Euler identity is an input here. -/
theorem diskBoundaryNonnegative (G : SimpleGraph V) (Q : Finset V)
    (base : V → ℤ) (price : V → V → ℤ) (allowance : ℤ)
    (hskew : ∀ u v, price u v = -price v u)
    (hsupp : ∀ u v, ¬ G.Adj u v → price u v = 0)
    (heuler : (∑ u ∈ Q, base u) =
      ∑ u ∈ Q, ((Finset.filter (G.Adj u) Qᶜ).card : ℤ) * allowance)
    (hprice : ∀ u ∈ Q, ∀ v ∈ Qᶜ, G.Adj u v → -allowance ≤ price u v) :
    0 ≤ ∑ u ∈ Q, vertexCharge base price u := by
  classical
  rw [chargeBoundary Q base price hskew, heuler, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro u hu
  have hcount : (((Finset.filter (G.Adj u) Qᶜ).card : ℤ) * allowance) =
      ∑ v ∈ Qᶜ, (if G.Adj u v then allowance else 0) := by
    rw [← Finset.sum_filter]
    simp
  rw [hcount, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro v hv
  by_cases h : G.Adj u v
  · rw [if_pos h]
    have hp := hprice u hu v hv h
    omega
  · simp [h, hsupp u v h]

#print axioms skewSumCancel
#print axioms chargeBoundary
#print axioms graphBoundaryBudget
#print axioms graphBudgetWithException
#print axioms degreeCapFromGraphBudget
#print axioms diskBoundaryNonnegative

end CapFreeEG
