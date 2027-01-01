import MathProofs.Erdos151.Ramsey34

/-! Check the degree-sum obstruction on every reference variant, including
the base itself. The two premises at the root use the 130-edge budget.
The comparison inside the cut is the strict reverse of the high quota. -/
open Finset
namespace Erdos151.Window96.Reference

abbrev Index := Fin 34
abbrev Table := Index → Index → Bool

def links (E : Table) (S : Finset Index) (v : Index) :=
  S.filter fun w => E v w = true

def total (E : Table) (S : Finset Index) (v : Index) :=
  ∑ w ∈ links E S v, (links E S w).card

def rest (E : Table) (x : Index) :=
  univ.filter fun w => w ≠ x ∧ ¬ E x w = true

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

theorem low :
    ∀ t ∈ examples34.map Prod.fst, ∀ x : Index,
      (links (variant34 t) univ x).card = 8 → total (variant34 t) univ x = 62 →
      ∃ v ∈ rest (variant34 t) x,
        let E := variant34 t
        let S := rest E x
        let d := (links E S v).card
        29 + d*d < total E S v + 5*d := by decide +kernel

end Erdos151.Window96.Reference
