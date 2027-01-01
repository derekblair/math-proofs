import MathProofs.DyadicRank.StoredHeadScratch
import MathProofs.DyadicRank.StoredWordPacketPrice

/-! Staging starts at a supplied base. The caller may reuse the
slice as soon as the streamed transcript is complete. -/
noncomputable section
namespace DyadicRank.StoredHead
open Batch (bits)
open StoredPivot (order scanFee)
open StoredStream (scan sorted)
open Sieve.Pinned.Discovery.Bitmap.Compaction.Flat (addr)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [LinearOrder I] [Fintype I] {n A k : ℕ} {d : Bank}

def run (A k b q : ℕ) (d : Bank) (L : I → List (Fin n)) :=
  let r := lay L (order I) (addr A k) d
  let a := staged n r.1 r.2.1
  (scan b q a.1 1,r.1,r.2.2+a.2)

def rate (A n : ℕ) := stamp A n + readCost A n

theorem run_spec (b q : ℕ) [Fact q.Prime] (R : I → Finset (Fin n))
    (hi : Fintype.card I ≤ n)
    (hd : k+cells (sorted R) (order I)*bits n ≤ d.size)
    (ha : k+cells (sorted R) (order I)*bits n < 2^A) :
    let z := run A k b q d (sorted R)
    z.1 = StoredWord.run b q R ∧
      Window k (k+cells (sorted R) (order I)*bits n) d z.2.1 ∧
      z.2.2 ≤ scanFee (ZMod q) R * rate A n := by
  obtain ⟨hw,hp,hc⟩ := lay_spec (sorted R) (order I) hd ha
  obtain ⟨he,ht⟩ := staged_spec q R hi (fun i => hp i (by simp [order]))
  refine ⟨?_,hw,?_⟩
  · simp only [run,he,StoredStream.scan_eq,StoredWord.run]
  · rw [rate,Nat.mul_add]
    exact Nat.add_le_add (hc.trans_le (Nat.mul_le_mul_right _
      ((cells_le R).trans (slots_le q R)))) ht

theorem arithmetic {q b : ℕ} [Fact q.Prime] (hq : q ≤ 2^b) (R : I → Finset (Fin n))
    (hi : Fintype.card I ≤ n)
    (hd : k+cells (sorted R) (order I)*bits n ≤ d.size)
    (ha : k+cells (sorted R) (order I)*bits n < 2^A) :
    let z := run A k b q d (sorted R)
    z.1.1 = (StoredPivot.run (ZMod q) R).map StoredWord.record ∧
      z.2.2+z.1.2 ≤ scanFee (ZMod q) R * (rate A n+StoredWord.rate b) := by
  obtain ⟨he,_,ht⟩ := run_spec b q R hi hd ha
  obtain ⟨hv,hc⟩ := StoredWord.run_spec hq R
  dsimp only
  rw [he,Nat.mul_add]
  exact ⟨hv,Nat.add_le_add ht hc⟩

end DyadicRank.StoredHead
