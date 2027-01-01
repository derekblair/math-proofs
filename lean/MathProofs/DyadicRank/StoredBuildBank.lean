import MathProofs.DyadicRank.StoredBuildPad
import MathProofs.DyadicRank.StoredBuildBlock

/-! Addresses use local vertex ordinals followed by the role
and padded coordinate. The two banks have identical shapes. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset Tape Tape.Formula
open StoredBind (Aux)
variable {n j R : ℕ} {I K : Type} [AddCommMonoid K]

abbrev Place (s t : Finset (Fin n)) := Fin s.card ⊕ Fin t.card
abbrev Cells (s t : Finset (Fin n)) (j R : ℕ) := Aux ((s.card+t.card)*(j*R))

def vertex (s : Finset (Fin n)) (x : Fin s.card) := (s.orderIsoOfFin rfl x).val

theorem vertex_sum (s : Finset (Fin n)) (f : Fin n → K) :
    (∑ x, f (vertex s x)) = ∑ x ∈ s, f x := by
  refine ((s.orderIsoOfFin rfl).toEquiv.sum_comp (fun x : s => f x.val)).trans ?_
  exact sum_attach s f

def pack (s t : Finset (Fin n)) (j R : ℕ) :
    Place s t × (Fin j × Fin R) ≃ Fin ((s.card+t.card)*(j*R)) :=
  (finSumFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

def address (s t : Finset (Fin n)) (b : Bool) (x : Place s t) (i : Fin j) (k : Fin R) :
    Cells s t j R := (b,pack s t j R (x,i,k))

def part (s t : Finset (Fin n)) (w : Col n I) (k : ℕ) : Bool → Place s t → Formula I
  | false, .inl x => (pick w k).1 (vertex s x)
  | true, .inr y => (pick w k).2 (vertex t y)
  | _, _ => .lit 0

def bank (s t : Finset (Fin n)) (R : ℕ) (a : Fin j → Col n I)
    (c : Cells s t j R) : Formula I :=
  let z := (pack s t j R).symm c.2
  part s t (a z.2.1) z.2.2.val c.1 z.1

theorem bank_at (s t : Finset (Fin n)) (a : Fin j → Col n I)
    (b : Bool) (x : Place s t) (i : Fin j) (k : Fin R) :
    bank s t R a (address s t b x i k) = part s t (a i) k.val b x := by
  simp only [bank,address,Equiv.symm_apply_apply]

end DyadicRank.StoredBuild
