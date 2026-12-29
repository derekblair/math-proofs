import MathProofs.DyadicRank.StoredTrafficVary

/-! Start and finish at arbitrary registers. The proof keeps the
correspondence between both dirty banks and the semantic adjoint
function, without requiring a distinguished numbering of the sites. -/
noncomputable section
namespace DyadicRank.StoredPhysical
open Batch (bits lt_two_pow)
open Tape (stacked)
open Tape.Words (regs)
open StoredJet (Program)
open StoredRam (FileOf)
open StoredFile (capacity ready site)
open StoredBatch.Packed (space surcharge)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p L b q : ℕ} {src : Bank}

def reserve (n p b L : ℕ) := StoredRam.common n p b L + surcharge n p b L +
  StoredFile.extra n p b L + StoredOnce.eachRead n p L

def play (n p b q L m : ℕ) {k : ℕ} (j : Tape.Formula.File (StoredJet.Site n p) k)
    (x : Tape.Formula.File (StoredJet.Site n p) k → ℕ) (src : Bank) (d : Bank × Bank) :=
  StoredOnce.execute (bits (StoredSource.capacity n p L)) m (bits (capacity n p b L))
    0 b q (bits (space n p b L)) 0 j x src d.1 d.2

set_option maxHeartbeats 2200000 in
theorem play_spec [Fact q.Prime] (hq : q ≤ 2^b) (P : Program n p)
    (hp : Tape.Ram.SimpleCode P.code) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L)
    (hs : StoredSource.Saved 0 (P.code.length+1) src 0 P.code)
    (j : FileOf P) (x : FileOf P → ZMod q) (d : Bank × Bank) (hd : ready n p b L d) :
    let y := play n p b q L (P.code.length+1) j (regs x) src d
    ready n p b L (y.1,y.2.1) ∧ y.2.2 ≤ reserve n p b L ∧
      ∀ i : FileOf P, (StoredFile.read (bits (capacity n p b L)) 0 b y.1 i).1 =
        ((stacked j P.code x).2.1 i).val ∧
        (StoredFile.read (bits (capacity n p b L)) 0 b y.1 i).2 ≤ site n p b L := by
  let A := bits (capacity n p b L)
  let B := bits (space n p b L)
  obtain ⟨ha,hc,hf⟩ := StoredFile.fits b P hl hk
  obtain ⟨hb,ht⟩ := StoredBatch.Packed.fits b P hl hk
  have hz := (StoredSource.fits P hl hk).1.trans_lt (lt_two_pow _)
  obtain ⟨h₁,h₂,h₃⟩ := StoredOnce.execute_eq A 0 b q B 0 P.code hp hz hs j (regs x) d.1 d.2
  obtain ⟨h₄,h₅,h₆⟩ := StoredStage.execute_eq hq P.code (hb.trans_lt (lt_two_pow _))
    (hb.trans hd.2) A 0 j (regs x) d.1
  obtain ⟨hi,hw,he,hu⟩ := StoredFile.execute_eq (ha.trans_lt (lt_two_pow _))
    (ha.trans hd.1) q B 0 P.code j (regs x) d.2
  obtain ⟨hm,hv,hy⟩ := StoredBatch.Packed.execute_spec hq P.code hp
    (hb.trans_lt (lt_two_pow _)) (hb.trans hd.2) j x
  have hr := (StoredBatch.ports b P hl hk).1
  have hc' := (StoredOnce.fits P hl hk).2
  dsimp only [play]
  rw [h₁,h₂,h₃,h₄,h₅,he]
  refine ⟨⟨hd.1.trans_eq hw.size.symm,hd.2.trans_eq hv.size.symm⟩,?_,fun i => ?_⟩
  · have hu' := (Nat.le_add_right _ _).trans_eq h₆
    exact Nat.add_le_add (hu'.trans (hu.trans
      (Nat.add_le_add (hy.trans (Nat.add_le_add hr ht)) hf))) hc'
  · rw [StoredFile.read_eq hi (ha.trans_lt (lt_two_pow _)) i]
    exact ⟨hm.read_val i,hc⟩

end DyadicRank.StoredPhysical
