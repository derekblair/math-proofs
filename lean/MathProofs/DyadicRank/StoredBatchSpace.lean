import MathProofs.DyadicRank.StoredBatchExecute
import MathProofs.DyadicRank.StoredBatchRank

/-! One bit interval suffices for all programs with the same bounds
on scratch space and length. Even the end cursor is representable. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Batch (bits bits_mono)
open StoredJet (Site Program)
open StoredRam (FileOf address registers)
open Tape.Ram (addrBits framePort)
open MomentPacked.Cursor (columns setup)
open Cache.Slots (transfer)
variable {n p L : ℕ}

def space (n p b L : ℕ) := (L+1)*stride b (address n p L)

def surcharge (n p b L : ℕ) :=
  extra (bits (space n p b L)) (L+1) b (address n p L)

theorem extra_mono (A b : ℕ) {s s' a a' : ℕ} (hs : s ≤ s') (ha : a ≤ a') :
    extra A s b a ≤ extra A s' b a' := by
  have hh := bits_mono hs
  dsimp only [extra,access,port,columns,setup,stride,framePort,Tape.Ram.frameBits,transfer]
  gcongr

theorem fits (b : ℕ) (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    let a := addrBits (FileOf P)
    let s := P.code.length+1
    let A := bits (space n p b L)
    stop 0 s (stride b a) ≤ space n p b L ∧ extra A s b a ≤ surcharge n p b L := by
  have hs : Fintype.card (FileOf P) ≤ registers n p L := by
    simp only [FileOf,Tape.Formula.File,Site,Sieve.Pinned.Role,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,registers]
    exact Nat.add_le_add le_rfl hk
  have ha : addrBits (FileOf P) ≤ address n p L := Nat.clog_mono_right 2 hs
  refine ⟨?_,extra_mono _ b (Nat.succ_le_succ hl) ha⟩
  simp only [stop,space,stride,Nat.zero_add]
  gcongr

end DyadicRank.StoredBatch.Packed
