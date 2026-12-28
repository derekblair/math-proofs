import MathProofs.DyadicRank.StoredFileExecute
import MathProofs.DyadicRank.StoredBatchSpace

/-! Reserve the maximum file width across prime calls. Smaller
programs touch only the corresponding prefix. -/
noncomputable section
namespace DyadicRank.StoredFile
open Batch (bits bits_mono)
open MomentPacked.Cursor (columns setup)
open StoredJet (Program Site)
open StoredRam (FileOf registers)
open StoredBatch.Packed (port stop space)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p L : ℕ}

def capacity (n p b L : ℕ) := registers n p L*b

def ready (n p b L : ℕ) (d : Bank × Bank) :=
  capacity n p b L ≤ d.1.size ∧ space n p b L ≤ d.2.size

def site (n p b L : ℕ) :=
  port (bits (capacity n p b L)) (registers n p L) b

def extra (n p b L : ℕ) :=
  cost (bits (capacity n p b L)) (L+1) (registers n p L) b

theorem port_mono (A b : ℕ) {s t : ℕ} (h : s ≤ t) : port A s b ≤ port A t b := by
  have hb := bits_mono h
  dsimp only [port,columns,setup]
  gcongr

theorem fits (b : ℕ) (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    let N := Fintype.card (FileOf P)
    let A := bits (capacity n p b L)
    stop 0 N b ≤ capacity n p b L ∧ port A N b ≤ site n p b L ∧
      cost A (P.code.length+1) N b ≤ extra n p b L := by
  have hs : Fintype.card (FileOf P) ≤ registers n p L := by
    simp only [FileOf,Tape.Formula.File,Site,Sieve.Pinned.Role,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,registers]
    exact Nat.add_le_add le_rfl hk
  refine ⟨?_,port_mono _ b hs,Nat.mul_le_mul ?_ (port_mono _ b hs)⟩
  · rw [stop,Nat.zero_add]
    exact Nat.mul_le_mul_right _ hs
  · omega

end DyadicRank.StoredFile
