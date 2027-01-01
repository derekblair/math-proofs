import MathProofs.DyadicRank.StoredBankScan
import MathProofs.DyadicRank.StoredHitBatch

/-! Start at the identity regardless of both banks' previous contents.
The schedule takes packets alone, with no offsets or field operations
supplied by the caller. -/
noncomputable section
namespace DyadicRank.StoredBank
open StoredHit (Fits refresh refresh_spec)
open StoredPivot (active scanFee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [LinearOrder I] [Fintype I] {n A b q c k : ℕ}
variable [Fact q.Prime] {m s : Bank}

def run (A b q c k : ℕ) (es : List (Fin n × Finset I)) (m s : Bank) :=
  let o := offsets I A b c
  let t := refresh A b c (1 : Matrix I I (ZMod q)) m
  let z := scan A b q c k o.1 o.2.1 es t.1 s
  { z with fee := o.2.2+t.2+z.fee }

theorem run_spec (hq : q ≤ 2^b) (R : I → Finset (Fin n))
    (h : Fits A b c k (Fintype.card I) m s) :
    let es := ((active R).sort (· ≤ ·)).map (StoredStream.packet R)
    let z := run A b q c k es m s
    let d := Fintype.card I
    z.steps = (StoredPivot.run (ZMod q) R).map StoredWord.record ∧
      Window c (c+d*(d*b)) m z.mem ∧ Window k (k+d*A) s z.buf ∧
      z.fee ≤ scanFee (ZMod q) R * rate A b := by
  let js := (active R).sort (· ≤ ·)
  obtain ⟨hp,hw,ht⟩ := refresh_spec hq (1 : Matrix I I (ZMod q)) h.matrix h.endMatrix
  obtain ⟨he,hu,hv,hf⟩ := scan_spec hq R h.pos (h.matrix.trans_eq hw.size.symm)
    h.endMatrix h.endList h.list js 1 hp
  have hj : js.toFinset = active R := by ext; simp [js]
  rw [← List.sum_toFinset _ (show js.Nodup from Finset.sort_nodup _ _),hj] at hf
  simp only [run,offsets_spec h.endMatrix,ht]
  refine ⟨he,hw.trans hu,hv,(Nat.add_le_add (start_le A b _) hf).trans_eq ?_⟩
  rw [← Nat.add_mul,← Nat.add_assoc]
  rfl

end DyadicRank.StoredBank
