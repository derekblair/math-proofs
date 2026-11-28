import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Int.Defs

namespace D20Atlas
def edges (i : Fin 7) : List (Fin 8 × Fin 8) :=
  match i.val with
| 0 => [(0,4),(0,6),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7)]
| 1 => [(0,4),(0,5),(0,6),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7)]
| 2 => [(0,4),(0,5),(0,6),(1,4),(1,5),(1,6),(2,6),(2,7),(3,6),(3,7),(4,7),(5,7)]
| 3 => [(0,4),(0,5),(1,4),(1,7),(2,5),(2,6),(3,6),(3,7),(4,6),(5,7)]
| 4 => [(0,3),(0,5),(1,4),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7)]
| 5 => [(0,3),(0,5),(0,7),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(4,7)]
| 6 => [(0,3),(0,4),(0,5),(1,4),(1,5),(1,6),(2,5),(2,6),(2,7),(3,6),(3,7),(4,7)]
  | _ => []
def deg (i : Fin 7) (v : Fin 8) : Nat :=
  ((edges i).filter (fun e => e.1 == v || e.2 == v)).length
def adj (i : Fin 7) (v w : Fin 8) : Bool :=
  (edges i).contains (v,w) || (edges i).contains (w,v)
def high (i : Fin 7) : Nat :=
  ((List.finRange 8).filter (fun v => 4 ≤ deg i v)).length
theorem minMax : ∀ i : Fin 7, ∀ v : Fin 8, 2≤deg i v ∧ deg i v≤4 := by decide
end D20Atlas

namespace E14Signature
open D20Atlas Finset
open scoped BigOperators

def eligible (k : Fin 7) (d : Nat) : Bool :=
  (k == 0 && d == 4) || (k == 1 && d == 4) ||
  (k == 3 && d == 3) || (k == 4 && d == 2) ||
  (k == 5 && d == 2)

def slots (k : Fin 7) : Nat :=
  ((List.finRange 8).filter (fun u => eligible k (deg k u))).length

theorem signature_cap : ∀ k : Fin 7,
    2 * (edges k).length + slots k ≤ 24 := by decide +kernel

theorem type_zero_margin : 2 * (edges 0).length + slots 0 ≤ 23 := by
  decide +kernel

/-- A shared recipient policy can combine heterogeneous budgets
without double counting the strict margin of any actual receiver. -/
theorem strict_discharge {V : Type*} [Fintype V] [DecidableEq V]
    (score : V → ℤ) (S : Finset V) (dst : V → V)
    (separate : Disjoint S (S.image dst))
    (high : ∀ v ∈ S, score v ≤ 1)
    (outside : ∀ v ∉ S, score v ≤ 0)
    (sink : ∀ v ∈ S.image dst, score v +
       ((S.filter (fun u => dst u = v)).card : ℤ) ≤ 0)
    (strict : ∃ v ∈ S.image dst, score v +
       ((S.filter (fun u => dst u = v)).card : ℤ) < 0) :
    ∑ v : V, score v < 0 := by
  classical
  let D := S.image dst
  let cost := fun v => ((S.filter (fun u => dst u = v)).card : ℤ)
  have hcNat : S.card = ∑ v ∈ D, (S.filter (fun u => dst u = v)).card :=
    Finset.card_eq_sum_card_image dst S
  have hc : (S.card : ℤ) = ∑ v ∈ D, cost v := by
    simpa [cost, Nat.cast_sum] using congrArg Int.ofNat hcNat
  have h1 : (∑ v ∈ S, score v) ≤ (S.card : ℤ) := by
    have h : (∑ v ∈ S, score v) ≤ ∑ _v ∈ S, (1 : ℤ) :=
      Finset.sum_le_sum high
    simpa using h
  have h2 : (∑ v ∈ D, (score v + cost v)) < ∑ _v ∈ D, (0 : ℤ) :=
    Finset.sum_lt_sum (fun v hv => sink v hv) strict
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero] at h2
  have hU : (∑ v : V, score v) ≤ ∑ v ∈ S ∪ D, score v :=
    Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _) (fun v _ hv =>
      outside v (fun hm => hv (Finset.mem_union_left _ hm)))
  rw [Finset.sum_union separate] at hU
  change (∑ v : V, score v) ≤ (∑ v ∈ S, score v) + (∑ v ∈ D, score v) at hU
  omega

#print axioms signature_cap
#print axioms type_zero_margin
#print axioms strict_discharge
end E14Signature
