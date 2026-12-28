import MathProofs.DyadicRank.StoredSourceExecute
import MathProofs.DyadicRank.StoredStageFeed

/-! One dirty source workspace at the common program allowance.
Its size and the surcharge depend on the address width and record
count, with no fields at residue width. -/
noncomputable section
namespace DyadicRank.StoredSource
open Batch (bits bits_mono)
open Cache.Slots (transfer)
open Tape.Ram (addrBits)
open StoredJet (Site Program)
open StoredRam (FileOf registers address)
open StoredBatch.Packed (access port)
open MomentPacked.Cursor (columns setup)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p L : ℕ}

def capacity (n p L : ℕ) := (L+1)*width (address n p L)

def extra (n p L : ℕ) := charge (bits (capacity n p L)) (L+1) (address n p L)

def ready (n p b L : ℕ) (d : Bank × Bank × Bank) :=
  capacity n p L ≤ d.1.size ∧ StoredFile.ready n p b L d.2

theorem fits (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    let a := addrBits (FileOf P)
    let s := P.code.length+1
    let A := bits (capacity n p L)
    0+s*width a ≤ capacity n p L ∧ charge A s a ≤ extra n p L := by
  have hs : Fintype.card (FileOf P) ≤ registers n p L := by
    simp only [FileOf,Tape.Formula.File,Site,Sieve.Pinned.Role,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,registers]
    exact Nat.add_le_add le_rfl hk
  have ha : addrBits (FileOf P) ≤ address n p L := Nat.clog_mono_right 2 hs
  have ht := bits_mono (Nat.succ_le_succ hl)
  constructor
  · dsimp only [capacity,width,Nat.zero_add]
    gcongr
  · dsimp only [extra,charge,writeFee,unitFee,access,port,columns,setup,width,transfer]
    gcongr

end DyadicRank.StoredSource
