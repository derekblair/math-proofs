import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators

namespace H13ChargeAtlas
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
end H13ChargeAtlas

open scoped BigOperators
namespace H13MixedSlots
open H13ChargeAtlas

def base (k : Fin 7) (d : Nat) : Bool :=
  (k == 0 && d == 4) || (k == 1 && d == 4) || (k == 3 && d == 3) ||
  (k == 4 && d == 2) || (k == 5 && d == 2)

def unitH13 (k : Fin 7) (d : Nat) : Bool :=
  k == 0 || k == 3 || k == 4 || (k == 1 && 3 ≤ d) || (k == 5 && d == 2)

def fifthRole (x : Fin 8) : Bool := x == 0 || x == 1 || x == 6 || x == 7

def group (code : Fin 256) : List (Fin 8) :=
  (List.finRange 8).filter (fun v => code.val.testBit v.val)

def independent (k : Fin 7) (S : List (Fin 8)) : Bool :=
  S.all (fun u => S.all (fun v => !adj k u v))

def off (k : Fin 7) (S : List (Fin 8)) : List (Fin 8) :=
  (List.finRange 8).filter (fun u => base k (deg k u) && !S.contains u &&
    S.all (fun v => !adj k u v))

def mixCheck (k : Fin 7) (q : Fin 256) : Bool :=
  let S := group q
  !(independent k S && S.all (fun u => unitH13 k (deg k u))) ||
  2 * (edges k).length + S.length + (off k S).length ≤ 24

theorem fullBank : ∀ (k : Fin 7) (q : Fin 256), mixCheck k q = true := by
  decide +kernel

def fifthCheck (q : Fin 256) : Bool :=
  let S := group q
  !(independent 5 S && S.all fifthRole) ||
  (5 * (off 5 S).length + S.length ≤ 10 &&
    (S.isEmpty || 5 * (off 5 S).length + S.length ≤ 7))

theorem fifthBank : ∀ q : Fin 256, fifthCheck q = true := by
  decide +kernel

def maskSum (k : Fin 7) (w : Fin 8) : Nat :=
  (((List.finRange 8).filter (adj k w)).map (fun y =>
    ((List.finRange 8).filter (fun x => x != w && !adj k w x && adj k y x)).length)).sum

theorem rootedRole : ∀ x : Fin 8,
    (deg 5 x = 3 ∧ maskSum 5 x = 5) ↔ fifthRole x = true := by
  decide +kernel

/-- A scaled score proof may distribute fractional credits with exact
integer numerators. The only global step is cancellation of the moves. -/
theorem strict_after_moves {V : Type*} [Fintype V] [DecidableEq V]
    (scaled : V → ℤ) (move : V → V → ℤ)
    (le : ∀ u, scaled u - (∑ v, move u v) + (∑ v, move v u) ≤ 0)
    (lt : ∃ u, scaled u - (∑ v, move u v) + (∑ v, move v u) < 0) :
    ∑ u, scaled u < 0 := by
  classical
  have A : (∑ u, (scaled u - (∑ v, move u v) + (∑ v, move v u))) <
      ∑ _u : V, (0 : ℤ) := by
    obtain ⟨w,hw⟩ := lt
    exact Finset.sum_lt_sum (fun v _ => le v) ⟨w,Finset.mem_univ w,hw⟩
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib] at A
  have EQ : (∑ u, ∑ v, move u v) = (∑ u, ∑ v, move v u) :=
    Finset.sum_comm
  rw [← EQ] at A
  simpa using A

#print axioms fullBank
#print axioms fifthBank
#print axioms rootedRole
#print axioms strict_after_moves
end H13MixedSlots
