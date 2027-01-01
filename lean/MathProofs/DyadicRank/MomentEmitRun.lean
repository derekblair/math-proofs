import MathProofs.DyadicRank.MomentEmitRecovery
import MathProofs.DyadicRank.MomentEmitOutput

/-! A measured draft and any proven bound on its scratch index
suffice. The cap used for allocation is at most the measured length. -/
noncomputable section
namespace DyadicRank.MomentEmit
open Batch (bits)
open Cache (readInts)
open Sieve Sieve.Pinned
variable {n p g J : ℕ}

def run (J M : ℕ) (a : Draft (Role p × Fin n)) (w : Rows n p)
    (old : InitialBank (WordSieve.bound n M p)) :=
  let y := writeCapped (min J a.length) a.length M a.expr w old
  (y.1,fee M a+y.2)

set_option maxHeartbeats 800000 in
theorem run_bound (o : Order (Fin n)) (N : Route.Input n) (hn : ∀ x, x ∉ N x)
    (M : ℕ) (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ j, small M (w j))
    (old : InitialBank (WordSieve.bound n M p))
    {a : Draft (Role p × Fin n)} {f : MomentSingle.Expr n p}
    (ha : Built a f) (hv : MomentSingle.Agrees f N) (hs : Tape.Ram.SimpleFormula f)
    (hj : f.peak ≤ J) (hl : f.size ≤ (n+1)*g) :
    let y := run J M a w old
    readInts (Role p) (Fin n) y.1 = Matrix.of (Pinned.entry N w) ∧
      y.1.size = (2+p)*n ∧ y.2 ≤ rows n g (bits n) (bits M) p := by
  obtain ⟨he,hy,hc⟩ := writeCapped_spec o N hn M f hv hs
    (le_min hj (MomentSingle.peak_le_size f)) (min_le_right _ _) le_rfl w hm hw old
  have hu := (MomentSingle.charge_bound n f.size M p (MomentShore.count_digits hl)).trans
    (MomentShore.absorb hl (bits M) p)
  simp only [run,ha.expr,ha.length]
  exact ⟨he,hy,Nat.add_le_add (fee_bound M ha hl) (hc.trans hu)⟩

end DyadicRank.MomentEmit
