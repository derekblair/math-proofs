import MathProofs.DyadicRank.StoredNetBody
import MathProofs.DyadicRank.StoredBuildCrossSize
import MathProofs.DyadicRank.StoredFastTree

/-! A local table holds both columns of each padded pair. Every
reference in a feature or a direct product reads a completed cell. -/
noncomputable section
namespace DyadicRank.StoredNet
open Finset
open StoredBuild (Col Fits bank bank_simple bank_size)
open StoredJet (Site)
variable {q b n p R D : ℕ} {N : Route.Input n}

def costRow (N : Route.Input n) (b p : ℕ) := StoredCut.price N (4*b+1) (StoredCut.grow p 0)

theorem twice_row (N : Route.Input n) (b p : ℕ) (s : Finset (Fin n)) :
    (∑ x ∈ s, StoredCut.price N (6*b+1) 2 x) ≤ 2 * ∑ x ∈ s, costRow N b p x := by
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold costRow StoredCut.price
  rw [mul_left_comm 2]
  exact Nat.mul_le_mul_left _ (by unfold StoredCut.unit; omega)

theorem bank_bound (s t : Finset (Fin n)) (a : Fin p → Col n (Site n p))
    (ha : ∀ i, Fits (StoredCut.price N (6*b+1) 2) (a i)) (hd : R ≤ D) :
    (table (bank s t R a)).Valid (Coeff q) ∧
    (table (bank s t R a)).cost ≤
      20*(((∑ x ∈ s, costRow N b p x)+(∑ y ∈ t, costRow N b p y))*(p*D)) := by
  have hc (x : Fin n) : 1 ≤ StoredCut.price N (6*b+1) 2 x :=
    (Nat.succ_pos (6*b)).trans_le (StoredCut.price_base N (6*b+1) 2 x)
  rw [table_cost]
  refine ⟨table_valid _ _ (bank_simple hc ha),(bank_size hc ha).trans ?_⟩
  refine (Nat.mul_le_mul (Nat.add_le_add (twice_row N b p s) (twice_row N b p t))
    (Nat.mul_le_mul_left (2*p) hd)).trans ?_
  rw [← mul_add]
  exact (show ∀ m : ℕ, (2*m)*(2*p*D) ≤ 20*(m*(p*D)) from fun m => by
    ring_nf
    omega) _

end DyadicRank.StoredNet
