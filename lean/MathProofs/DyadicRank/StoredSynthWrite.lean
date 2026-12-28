import MathProofs.DyadicRank.StoredSynthDispatch
import MathProofs.DyadicRank.StoredStageWrite

/-! Connect the uniform family to physical register and record
slices and signed readback. The bound on the second projection
prices execution only. Search tests are counted separately. -/
noncomputable section
namespace DyadicRank.StoredSynth
open Batch (bits)
open StoredJet (Site)
open StoredFast (oddBits OddBank oddLength coefficient)
open StoredBias (credit fixed rate answer)
open MomentLocal (quota)
open WordSieve (bound)
open Sieve.Pinned (Rows entry)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p r M j : ℕ} {N : Fin n → List (Fin n)}

def write (N : Fin n → List (Fin n)) (M L : ℕ) (w : Rows n p)
    (d : Bank × Bank) (old : OddBank 2 (bound n M p)) (j : ℕ) (a : Bank) :=
  StoredStage.write M L (dispatch N p L) w d old j a

set_option maxHeartbeats 1600000 in
theorem write_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (w : Rows n p) (hm : 1 ≤ M) (hw : ∀ i, Sieve.small M (w i))
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (d : Bank × Bank)
    (hd : StoredFile.ready n p (oddBits 2 (bound n M p)) (oddLength o N M r p) d)
    (old : OddBank 2 (bound n M p)) (a : Bank)
    (hu : j+(2+p)*n*(bits (bound n M p)+1) ≤ a.size) :
    let B := bound n M p
    let Q := quota n (Arena.entries N) r p
    let C := coefficient (depth o) p (oddBits 2 B)
    let u := write N M (Q*C) w d old j a
    Window j (j+(2+p)*n*(bits B+1)) a u.1 ∧
      (∀ i : Site n p, answer j (bits B) u.1 i = entry N w i.1 i.2) ∧
      u.2 + credit B n p ≤ fixed n M p (Q*C) + Q*rate n M p Q C j := by
  have hQ : n ≤ quota n (Arena.entries N) r p :=
    (Nat.le_succ n).trans (MomentLocal.quota_base n (Arena.entries N) hr hp).1
  exact StoredStage.write_spec o hn w hm hw (coefficient (depth o) p (oddBits 2 (bound n M p)))
    hQ (dispatch N p (oddLength o N M r p))
    (dispatch_ready o hn hr hp ha le_rfl) d hd old a hu

end DyadicRank.StoredSynth
