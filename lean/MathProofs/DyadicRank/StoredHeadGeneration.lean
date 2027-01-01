import MathProofs.DyadicRank.StoredHeadSchedule
import MathProofs.DyadicRank.StoredHeadControl

/-! Charge each selector once when building the family. The
collision calls reuse the same program for a fixed prime. -/
noncomputable section
namespace DyadicRank.StoredHead
open Route (Input)
open MomentLocal (quota)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p r : ℕ} {N : Input n} {d : Bank}

def generation (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n)) (N : Input n)
    (p w : ℕ) (d : Bank) :=
  let fee := if h : 0 < n then
    (tests σ B (StoredPad.order o) (StoredPad.hostList N ⟨0,h⟩) p d).sum else 0
  bill σ B o N p w d + fee

def budget (n e h p Q B w : ℕ) :=
  reserve n e h p Q B w + Radix.requests B * choices (n+n) p (h+1)

theorem generation_bound (σ : PrimeTable.Screening) (B : ℕ) (o : Order (Fin n))
    (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hd : room n (Arena.entries N) ≤ d.size) (w : ℕ) :
    generation σ B o N p w d ≤ budget n (Arena.entries N) (depth o) p
      (quota n (Arena.entries N) r p) B w := by
  dsimp only [generation,budget]
  refine Nat.add_le_add (bill_bound σ B o hn hr hp ha hd w) ?_
  by_cases h : 0 < n
  · have hs := (enlarged (N := N) ⟨0,h⟩).trans_le hd
    simp only [dite_eq_left h,tests_eq hs,StoredPad.depth_order o h,le_refl]
  · rw [dite_eq_right h]
    exact Nat.zero_le _

end DyadicRank.StoredHead
