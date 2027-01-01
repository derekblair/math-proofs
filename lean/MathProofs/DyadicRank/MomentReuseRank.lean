import MathProofs.DyadicRank.MomentReuseRun
import MathProofs.DyadicRank.MomentLocalOutput

/-! A single capacity and a single admission test in the fast
local regime. The numeric bound uses only input digit lengths. -/
noncomputable section
namespace DyadicRank.MomentReuse
open Batch (bits)
open MomentLocal (Fits quota rankRate factor stretch workRate ioRate)
open MomentWire (Cells need)
open Route (Input)
open Sieve Sieve.Pinned
variable {n r p : ℕ}

theorem capacity_le (o : Order (Fin n)) (N : Input n) (M : ℕ)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Fits o N r p) :
    let z := quota n (Arena.entries N) r p*(4*stretch (bits n) p)
    capacity o N M p ≤ z*max
      (workRate (bits n) (bits n+1+bits (factor n (Arena.entries N) r p)) (bits M) p)
      (ioRate (bits n) (bits M) p) := by
  obtain ⟨hf,hj⟩ := MomentLocal.rank_space o N M hr hp h
  exact max_le (hf.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    (hj.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

theorem run_fast (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (h : Fits o N r p) {s : Cells}
    (hs : capacity o N M p ≤ s.length) :
    let y := run o N M w s
    Answer N M w s (need o N M p) y.1 ∧
      y.2 + saved o N M p ≤ quota n (Arena.entries N) r p *
        rankRate (bits n) (bits (Arena.entries N)) (bits r) (bits M) p := by
  obtain ⟨he,hc⟩ := run_spec o N hn M w hm hw (MomentLocal.factor_size o N h) hs
  exact ⟨he,hc.trans (MomentLocal.rank_price _ _ _ hr hp)⟩

end DyadicRank.MomentReuse
