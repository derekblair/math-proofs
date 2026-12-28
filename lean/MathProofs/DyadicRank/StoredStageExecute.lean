import MathProofs.DyadicRank.StoredStagePrice
import MathProofs.DyadicRank.StoredFileExecute

/-! The direct record writer feeds the existing bit-bank passes.
Both final banks agree exactly, and only the initial price changes. -/
noncomputable section
namespace DyadicRank.StoredStage
open Arena (narrow)
open Batch (bits)
open Tape (Code)
open Tape.Ram (addrBits)
open Cache.Slots (transfer)
open StoredBatch.Packed (stride stop)
open StoredFile (init rise lower)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] [DecidableEq I] {B l b q : ℕ} {a : Bank}

def execute (A k b q B l : ℕ) (ps : Code I) (j : I) (x : I → ℕ) (d a : Bank) :=
  let n := ps.length+1
  let u := stage q b B l ps a
  let s := init A k b x d
  let z := rise I A k b q B l n n s.1 u.1 (narrow (bits n) 0)
  let v := init A k b (fun i => if i = j then 1 else 0) z.file
  let y := lower I A k b q B l n z.bank (n+1) z.pos v.1
  (y.1,z.bank,u.2+s.2+z.cost+v.2+y.2+2*Fintype.card I*transfer (addrBits I) b)

set_option maxHeartbeats 1000000 in
theorem execute_eq [Fact q.Prime] (hq : q ≤ 2^b) (ps : Code I)
    (ha : stop l (ps.length+1) (stride b (addrBits I)) < 2^B)
    (hd : stop l (ps.length+1) (stride b (addrBits I)) ≤ a.size)
    (A k : ℕ) (j : I) (x : I → ℕ) (d : Bank) :
    let z := execute A k b q B l ps j x d a
    let y := StoredFile.execute A k b q B l ps j x d a
    z.1 = y.1 ∧ z.2.1 = y.2.1 ∧
      z.2.2+saved b (addrBits I) ps.length = y.2.2 := by
  have add (u v r s t f g h : ℕ) (he : u+v = r) :
      u+s+t+f+g+h+v = r+s+t+f+g+h := by omega
  obtain ⟨_,_,he,hc⟩ := compare hq ps ha hd
  dsimp only [execute,StoredFile.execute]
  rw [he]
  exact ⟨rfl,rfl,add _ _ _ _ _ _ _ _ hc⟩

end DyadicRank.StoredStage
