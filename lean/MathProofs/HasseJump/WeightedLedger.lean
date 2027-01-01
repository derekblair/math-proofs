import MathProofs.HasseJump.WeightedDebits
import MathProofs.HasseJump.AnnotationSparseTable

/-! # Multiplicity tables over the unconditional maximum tables

The maximum for a key is independent of the prefix. Rejected words
share one absorbing cell. Only the two panels and the leaf flags test
prefix bits. The second charge is evaluated at the fork and discarded.
-/

namespace HasseJump.Clique.Verifier.Weighted.Ties
open SignedDecisions (clip)
open Sparse (Ledger)

abbrev Cell (V K : Type) := Option (Row V K)
abbrev Inputs (V K : Type) := (Cell V K × Cell V K) × Panel K × Panel K

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype K]

scoped instance cellEq : DecidableEq (Cell V K) := by
  letI : DecidableEq (Row V K) := inferInstance
  exact inferInstanceAs (DecidableEq (Option (Row V K)))

def advance (best : Finset (Row V K)) (g : Row V K → Row V K) : Cell V K → Cell V K
  | none => none
  | some a => if g a ∈ best then some (g a) else none

def merge (xs : List V) (w : V × V → ℤ) (l r : Term V K)
    (best : Finset (Row V K)) : Inputs V K → Cell V K
  | ((some a,some b),p,q) =>
    let z := joinRow xs (clip w) l r a b p q
    if z ∈ best ∧ toll (debit w) l r a.1.2 b.1.2 p q = 0 then some z else none
  | _ => none

def flags (xs : List V) (v : V) (i : K) (b : Bool × Bool) : Cell V K :=
  some (single xs v i b.1 b.2)

def book (xs : List V) (ks : List K) (w : V × V → ℤ) : Term V K → Ledger (Cell V K)
  | .empty _ => Ledger.literal 0 (fun _ : Unit => []) (fun _ => some (start V K))
  | .leaf v i => Ledger.literal 2 Counter.leafBits (flags xs v i)
  | .paint i j t => (book xs ks w t).map
      (advance (table xs (clip w) (.paint i j t)) (paintRow xs i j t))
  | .link i j t => (book xs ks w t).map
      (advance (table xs (clip w) (.link i j t)) (linkRow xs i j t))
  | .fork l r =>
    let m := Sparse.panel ks
    (((book xs ks w l).prod (book xs ks w r)).prod (m.prod m)).map
      (merge xs w l r (table xs (clip w) (.fork l r)))

def finalBit (target : ℕ) : Cell V K → Bool
  | none => false
  | some z => Sparse.pass z.1.1 && decide (z.2 = target)

def count (xs : List V) (ks : List K) (w : V × V → ℤ) (t : Term V K) (p : List Bool) : ℕ :=
  let a := book xs ks w t
  let target := value xs (clip w) t
  a.eval p fun u => if p.length ≤ a.width ∧ finalBit target u = true then 1 else 0

theorem width_eq [Fintype V] (xs : List V) (ks : List K) (w : V × V → ℤ) (t : Term V K) :
    (book xs ks w t).width = (questions ks t).length := by
  induction t with
  | empty i => rfl
  | leaf v i => rfl
  | paint i j t ih => exact ih
  | link i j t ih => exact ih
  | fork l r il ir =>
    change (book xs ks w l).width + (book xs ks w r).width +
      (ks.length * ks.length + ks.length * ks.length) = _
    rw [il,ir,questions]
    simp only [List.length_append,List.length_map,List.length_product]

end HasseJump.Clique.Verifier.Weighted.Ties
