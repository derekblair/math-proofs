import MathProofs.DyadicRank.MomentChoiceSpace
import MathProofs.DyadicRank.MomentTransferMass

/-! Apply the incidence and rank allowance to either count, before
or after pruning. The proof never asks the selector to know r. -/
noncomputable section
namespace DyadicRank.MomentChoice
open MomentLocal (root quota quota_base reduced Fits)
open MomentTransfer (loss)
open MomentTail (window)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p r M : ℕ} {N : Input n} {o : Order (Fin n)} {w : Rows n p}

theorem window_le (n e r p : ℕ) : window n e r p ≤ 2*quota n e r p := by
  unfold window quota
  rw [Nat.add_mul n 1,Nat.one_mul,Nat.mul_assoc 2 e]
  omega

theorem units_walk (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : walks (reduced N M w) ≤ window n (Arena.entries N) r p) :
    units o N M w ≤ 4*quota n (Arena.entries N) r p := by
  obtain ⟨hn,he⟩ := quota_base n (Arena.entries N) hr hp
  have hj : jobs o (reduced N M w) p ≤ 2*quota n (Arena.entries N) r p :=
    (min_le_left _ _).trans (h.trans (window_le _ _ _ _))
  unfold units
  omega

theorem units_local (hr : 1 ≤ r) (hp : 3 ≤ p)
    (h : root o (reduced N M w) p ≤ 2^depth o + quota n (Arena.entries N) r p) :
    units o N M w ≤ 5*quota n (Arena.entries N) r p := by
  obtain ⟨hn,he⟩ := quota_base n (Arena.entries N) hr hp
  have hj : jobs o (reduced N M w) p ≤ 2^depth o + quota n (Arena.entries N) r p :=
    (min_le_right _ _).trans h
  have ht := MomentShore.tree_rows o
  unfold units
  omega

theorem units_original (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Fits o N r p) :
    units o N M w ≤ (2+3*loss (2+p))*quota n (Arena.entries N) r p := by
  obtain ⟨hn,he⟩ := quota_base n (Arena.entries N) hr hp
  have ht := MomentShore.tree_rows o
  have hb : root o N p ≤ 3*quota n (Arena.entries N) r p := by
    unfold Fits at h
    omega
  have hj : jobs o (reduced N M w) p ≤ loss (2+p)*(3*quota n (Arena.entries N) r p) :=
    (min_le_right _ _).trans ((MomentTransfer.root_le (MomentPrune.selected N M w) o N p).trans
      (Nat.mul_le_mul_left _ hb))
  unfold units
  refine (Nat.add_le_add (show n+1+Arena.entries N ≤ 2*quota n (Arena.entries N) r p by omega)
    hj).trans_eq ?_
  ring

def Covered (o : Order (Fin n)) (N : Input n) (M : ℕ) (w : Rows n p) (r : ℕ) :=
  walks (reduced N M w) ≤ window n (Arena.entries N) r p ∨
    root o (reduced N M w) p ≤ 2^depth o + quota n (Arena.entries N) r p ∨ Fits o N r p

theorem units_covered (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Covered o N M w r) :
    units o N M w ≤ (2+3*loss (2+p))*quota n (Arena.entries N) r p := by
  have hl : 1 ≤ loss (2+p) := pow_pos (by decide : 0 < 3) _
  rcases h with h|h|h
  · exact (units_walk hr hp h).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (units_local hr hp h).trans (Nat.mul_le_mul_right _ (by omega))
  · exact units_original hr hp h

end DyadicRank.MomentChoice
