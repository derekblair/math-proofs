import MathProofs.DyadicRank.StoredStageLoad

/-! Relative to the two-store schedule, remove the initialization,
its final guard, and a frame transfer for every record. Charge a
bounded comparison for every destination including the stop. -/
noncomputable section
namespace DyadicRank.StoredStage
open Batch (bits)
open Tape (Code)
open Tape.Ram (addrBits framePort frameBits initRate)
open StoredBatch.Packed (stride stop access port load load_spec Image)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {A k b q : ℕ} {a : Bank}

def saved (b d l : ℕ) :=
  let L := bits (l+1)
  (l+1)*(initRate b d L+frameBits b d+1)+(L+1)

theorem saved_eq (A b d l : ℕ) :
    let n := l+1
    b+2+fee A n b d l+saved b d l = StoredRam.stageCost b d l +
      n*(port A n (stride b d)+framePort b d (bits n)) := by
  dsimp only [fee,saved,StoredRam.stageCost,StoredRam.width,access,framePort,Cache.Slots.transfer]
  ring

theorem compare [Fact q.Prime] (hq : q ≤ 2^b) (ps : Code I)
    (ha : stop k (ps.length+1) (stride b (addrBits I)) < 2^A)
    (hd : stop k (ps.length+1) (stride b (addrBits I)) ≤ a.size) :
    let n := ps.length+1
    let z := stage q b A k ps a
    let m := StoredRam.stage q b ps
    let u := load A k n m.1 a
    Image k n z.1 m.1 ∧ Window k (stop k n (stride b (addrBits I))) a z.1 ∧
      z.1 = u.1 ∧ z.2+saved b (addrBits I) ps.length = m.2+u.2 := by
  obtain ⟨hm,_,hc⟩ := StoredRam.stage_spec hq ps
  obtain ⟨hi,hw,ht⟩ := load_spec _ hm ha hd
  dsimp only
  rw [stage_spec hq ps ha a]
  refine ⟨hi,hw,rfl,?_⟩
  rw [hc,ht]
  exact saved_eq A b (addrBits I) ps.length

end DyadicRank.StoredStage
