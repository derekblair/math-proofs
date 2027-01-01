import MathProofs.DyadicRank.StoredOnceExecute

/-! At fixed upper bounds the one-time price and the price of
each replay are separately monotone in the program dimensions. -/
noncomputable section
namespace DyadicRank.StoredOnce
open Batch (bits bits_mono)
open Cache.Slots (transfer)
open Tape.Ram (addrBits)
open StoredJet (Program Site)
open StoredRam (FileOf registers address)
open StoredSource (capacity writeFee unitFee width)
open StoredBatch.Packed (access port)
open MomentPacked.Cursor (columns setup)
variable {n p L : ℕ}

def first (n p L : ℕ) :=
  (L+1)*writeFee (bits (capacity n p L)) (L+1) (width (address n p L))

def eachRead (n p L : ℕ) :=
  (L+1)*unitFee (bits (capacity n p L)) (L+1) (width (address n p L))

def extra (n p L t : ℕ) := first n p L+t*eachRead n p L

theorem saved (n p L t : ℕ) :
    extra n p L (t+1)+t*first n p L = (t+1)*StoredSource.extra n p L := by
  unfold extra first eachRead StoredSource.extra StoredSource.charge
  ring

theorem fits (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    let m := P.code.length+1
    let w := width (addrBits (FileOf P))
    let D := bits (capacity n p L)
    m*writeFee D m w ≤ first n p L ∧ m*unitFee D m w ≤ eachRead n p L := by
  have hs : Fintype.card (FileOf P) ≤ registers n p L := by
    simp only [FileOf,Tape.Formula.File,Site,Sieve.Pinned.Role,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,registers]
    exact Nat.add_le_add le_rfl hk
  have ha : addrBits (FileOf P) ≤ address n p L := Nat.clog_mono_right 2 hs
  have ht := bits_mono (Nat.succ_le_succ hl)
  dsimp only [first,eachRead,writeFee,unitFee,access,port,columns,setup,width,transfer]
  constructor <;> gcongr

end DyadicRank.StoredOnce
