import Mathproofs.Combinatorics.TournamentDiameterFourCrossedInduction
import Mathproofs.Combinatorics.TournamentDiameterFourRelabel

/-! Remove the arbitrary arm ordering from the fully crossed theorem. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament)

variable {V : Type*} [DecidableEq V]

/-- The fully crossed radius-two theorem for arbitrary arm order.
    Equal bundle sizes remain distinct arms. -/
theorem fully_crossed (A : V → V → Prop) [DecidableRel A]
    (T : Tournament A) (host : Finset V) (a b : ℕ) (x : Fin b → ℕ) (y : Fin a → ℕ)
    (counts : 0 < a+b) (xp : ∀ i, 0 < x i) (yp : ∀ i, 0 < y i)
    (size : host.card = hostOrder (∑ i : Fin b, x i) (∑ i : Fin a, y i) a b) :
    CrossedHostCopy A host x y := by
  obtain ⟨ex,ox,sx⟩ := exists_descending_bundle_reindex b x
  obtain ⟨ey,oy,sy⟩ := exists_descending_bundle_reindex a y
  apply crossed_copy_of_relabel A host x y ex ey
  apply fully_crossed_sorted A T host a b _ _ counts
    (fun i => xp (ex i)) (fun i => yp (ey i)) ox oy
  rw [sx,sy]
  exact size

#print axioms Sumner.DiameterFour.fully_crossed

end Sumner.DiameterFour
