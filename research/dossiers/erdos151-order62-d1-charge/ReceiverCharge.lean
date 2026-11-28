import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Int.Defs

namespace D1ChargeAtlas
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
end D1ChargeAtlas

namespace ReceiverCharge
open Finset
open scoped BigOperators

def edgePairs : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def tailEdges (b : Nat) : List (Nat × Nat) :=
  (edgePairs.zipIdx.filter (fun p => b.testBit p.2)).map Prod.fst

def adj (b x y : Nat) : Bool :=
  (tailEdges b).contains (min x y, max x y)

def triangleFree (b : Nat) : Bool :=
  (List.range 4).all fun i =>
    (List.range 4).all fun j =>
      (List.range 4).all fun k => !(adj b i j && adj b j k && adj b i k)

def td (b u : Nat) : Nat :=
  ((List.range 4).filter (adj b u)).length

def weights : List (List Nat) :=
  [[1,1,1,1],
   [0,1,1,2],[0,1,2,1],[0,2,1,1],
   [1,0,1,2],[1,0,2,1],[1,1,0,2],
   [1,1,2,0],[1,2,0,1],[1,2,1,0],
   [2,0,1,1],[2,1,0,1],[2,1,1,0]]

def pass (b : Nat) (m : List Nat) : Bool :=
  !triangleFree b || (
    (tailEdges b).length ≤ 4 &&
    ((List.range 4).filter fun u => 4 ≤ td b u + (m[u]?.getD 0)).length ≤ 1)

theorem tailBank : (List.range 64).all (fun b => weights.all (pass b)) = true := by
  decide +kernel

theorem tailCap {b : Nat} {m : List Nat} (hb : b < 64) (hm : m ∈ weights) :
    pass b m = true := by
  exact (List.all_eq_true.mp ((List.all_eq_true.mp tailBank) b (List.mem_range.mpr hb))) m hm

theorem negative_after_fibres {V : Type*} [Fintype V] [DecidableEq V]
    (score : V → ℤ) (S : Finset V) (dst : V → V) (hS : S.Nonempty)
    (high : ∀ v ∈ S, score v ≤ 1)
    (outside : ∀ v ∉ S, score v ≤ 0)
    (separate : Disjoint S (S.image dst))
    (sink : ∀ v ∈ S.image dst, score v ≤ -3)
    (fibre : ∀ v ∈ S.image dst, (S.filter (fun u => dst u = v)).card ≤ 2) :
    ∑ v, score v < 0 := by
  classical
  let D := S.image dst
  have hc : S.card ≤ 2 * D.card := by
    have h : S.card = ∑ v ∈ D, (S.filter (fun u => dst u = v)).card :=
      Finset.card_eq_sum_card_image dst S
    rw [h]
    have b : (∑ v ∈ D, (S.filter (fun u => dst u = v)).card) ≤ ∑ _v ∈ D, (2 : ℕ) :=
      Finset.sum_le_sum (fun v hv => fibre v hv)
    simpa [mul_comm] using b
  have hD : 0 < D.card := Finset.card_pos.mpr (hS.image dst)
  have h1 : (∑ v ∈ S, score v) ≤ (S.card : ℤ) := by
    have h : (∑ v ∈ S, score v) ≤ ∑ _v ∈ S, (1 : ℤ) :=
      Finset.sum_le_sum high
    simpa using h
  have h2 : (∑ v ∈ D, score v) ≤ -((D.card : ℤ) * 3) := by
    have h : (∑ v ∈ D, score v) ≤ ∑ _v ∈ D, (-3 : ℤ) :=
      Finset.sum_le_sum sink
    simpa [Int.nsmul_eq_mul] using h
  have hu : (∑ v : V, score v) ≤ ∑ v ∈ S ∪ D, score v :=
    Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _) (by
      intro v _ h
      exact outside v (fun hv => h (Finset.mem_union_left _ hv)))
  rw [Finset.sum_union separate] at hu
  change (∑ v : V, score v) ≤ (∑ v ∈ S, score v) + (∑ v ∈ D, score v) at hu
  omega

open D1ChargeAtlas in
theorem marked_eight_ten_edges : ∀ i : Fin 7, 10 ≤ (edges i).length := by
  decide +kernel

open D1ChargeAtlas in
theorem capped_marked_eight_high : ∀ (i : Fin 7) (u : Fin 8),
    deg i u = 4 → (edges i).length ≤ 10 → i = 0 ∧ high i = 2 := by
  decide +kernel

theorem another_positive {V : Type*} [Fintype V] [DecidableEq V]
    (score : V → ℤ) (S : Finset V) (dst : V → V) (hS : S.Nonempty)
    (high : ∀ v ∈ S, score v ≤ 1)
    (separate : Disjoint S (S.image dst))
    (sink : ∀ v ∈ S.image dst, score v ≤ -3)
    (fibre : ∀ v ∈ S.image dst, (S.filter (fun u => dst u = v)).card ≤ 2)
    (nonneg : 0 ≤ ∑ v, score v) :
    ∃ v ∉ S, 0 < score v := by
  by_contra h
  have other : ∀ v ∉ S, score v ≤ 0 := by
    intro v hv
    exact le_of_not_gt (fun hp => h ⟨v,hv,hp⟩)
  exact not_lt_of_ge nonneg
    (negative_after_fibres score S dst hS high other separate sink fibre)

#print axioms marked_eight_ten_edges
#print axioms capped_marked_eight_high
#print axioms another_positive
#print axioms tailCap
#print axioms negative_after_fibres
end ReceiverCharge

namespace E14OldDAtlas
open D1ChargeAtlas

def hit (i : Fin 7) (w x : Fin 8) : Nat :=
  ((List.finRange 8).filter (fun y => adj i w y && adj i x y)).length

theorem degree_cap : ∀ (i : Fin 7) (w : Fin 8), deg i w ≤ 4 := by
  decide +kernel

theorem far_link : ∀ (i : Fin 7) (w x : Fin 8),
    x ≠ w → adj i w x = false → hit i w x = 0 → deg i w ≤ 2 := by
  decide +kernel

theorem adjacent_hits : ∀ (i : Fin 7) (w x y : Fin 8),
    x ≠ w → y ≠ w → x ≠ y →
    adj i w x = false → adj i w y = false → adj i x y = true →
    hit i w x ≤ 1 → hit i w y ≤ 1 → deg i w ≤ 3 := by
  decide +kernel


#print axioms degree_cap
#print axioms far_link
#print axioms adjacent_hits
end E14OldDAtlas
