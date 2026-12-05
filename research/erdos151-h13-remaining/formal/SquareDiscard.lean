import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace SquareDiscard

def next (i : Fin 4) : Fin 4 :=
  ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

def hit (p : Fin 4 → Bool) : Nat :=
  if (List.finRange 4).any p then 1 else 0

def full (p : Fin 4 → Bool) : Nat :=
  if (List.finRange 4).all p then 1 else 0

def m (p : Fin 4 → Bool) : Nat :=
  ∑ i : Fin 4, if p i then 1 else 0

def e (p : Fin 4 → Bool) : Nat :=
  ∑ i : Fin 4, if p i && p (next i) then 1 else 0

def pack (a b c d : Bool) (i : Fin 4) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

-- The cyclic order is the actual successor relation, not the numeric
-- enumeration of an arbitrary embedded square.
theorem atPoint (p : Fin 4 → Bool) : hit p + e p ≤ m p + full p := by
  have h : ∀ a b c d : Bool,
      let q : Fin 4 → Bool := pack a b c d
      hit q + e q ≤ m q + full q := by decide
  have hp : p = pack (p 0) (p 1) (p 2) (p 3) := by
    funext i
    fin_cases i <;> rfl
  rw [hp]
  exact h (p 0) (p 1) (p 2) (p 3)

/-- Counting the overlaps of deletion blocks around a cyclic square.
No restriction on the size of the common intersection is assumed. -/
theorem union_add_overlaps {V : Type*} [Fintype V] [DecidableEq V]
    (D : Fin 4 → Finset V) :
    (Finset.univ.biUnion D).card +
      (∑ i : Fin 4, (D i ∩ D (next i)).card) ≤
    (∑ i : Fin 4, (D i).card) +
      (Finset.univ.filter (fun v : V => ∀ i, v ∈ D i)).card := by
  let p (v : V) (i : Fin 4) : Bool := decide (v ∈ D i)
  have h0 := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => atPoint (p v))
  simp only [Finset.sum_add_distrib, e, m] at h0
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun v : V => fun i : Fin 4 => if p v i && p v (next i) then 1 else 0),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun v : V => fun i : Fin 4 => if p v i then 1 else 0)] at h0
  have cardCount (S : Finset V) :
      (∑ v : V, if v ∈ S then (1 : Nat) else 0) = S.card := by simp
  have hHit : (∑ v : V, hit (p v)) = (Finset.univ.biUnion D).card := by
    rw [← cardCount]
    apply Finset.sum_congr rfl
    intro v _
    simp [hit,p,List.any_eq_true]
  have hFull : (∑ v : V, full (p v)) =
      (Finset.univ.filter (fun v : V => ∀ i, v ∈ D i)).card := by
    rw [← cardCount]
    apply Finset.sum_congr rfl
    intro v _
    simp [full,p,List.all_eq_true]
  rw [hHit,hFull] at h0
  have hE :
      (∑ i : Fin 4, ∑ v : V, if p v i && p v (next i) then 1 else 0) =
        ∑ i : Fin 4, (D i ∩ D (next i)).card := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← cardCount (D i ∩ D (next i))]
    apply Finset.sum_congr rfl
    intro v _
    simp [p, Bool.and_eq_true]
  have hM :
      (∑ i : Fin 4, ∑ v : V, if p v i then 1 else 0) =
        ∑ i : Fin 4, (D i).card := by
    apply Finset.sum_congr rfl
    intro i _
    simp [p]
  rwa [hE, hM] at h0

#print axioms atPoint
#print axioms union_add_overlaps

end SquareDiscard
