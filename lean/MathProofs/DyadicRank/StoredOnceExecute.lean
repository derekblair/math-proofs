import MathProofs.DyadicRank.StoredOnceStage

/-! Each execution receives only the source bank, register layout
and record count. The reference code is used in the proof. -/
noncomputable section
namespace DyadicRank.StoredOnce
open Arena (narrow)
open Batch (bits)
open Cache.Slots (transfer)
open Tape (Code)
open Tape.Ram (addrBits SimpleCode)
open StoredSource (Saved unitFee width)
open StoredFile (init rise lower)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] [DecidableEq I] {D : ℕ} {src : Bank}

def execute (D m A k b q B l : ℕ) (j : I) (x : I → ℕ) (src d a : Bank) :=
  let u := stage I D m q b B l src a
  let s := init A k b x d
  let z := rise I A k b q B l m m s.1 u.1 (narrow (bits m) 0)
  let v := init A k b (fun i => if i = j then 1 else 0) z.file
  let y := lower I A k b q B l m z.bank (m+1) z.pos v.1
  (y.1,z.bank,u.2+s.2+z.cost+v.2+y.2+2*Fintype.card I*transfer (addrBits I) b)

set_option maxHeartbeats 1200000 in
theorem execute_eq (A k b q B l : ℕ) (ps : Code I) (hp : SimpleCode ps)
    (ha : 0+(ps.length+1)*width (addrBits I) < 2^D)
    (hs : Saved 0 (ps.length+1) src 0 ps)
    (j : I) (x : I → ℕ) (d a : Bank) :
    let m := ps.length+1
    let y := execute D m A k b q B l j x src d a
    let z := StoredStage.execute A k b q B l ps j x d a
    y.1 = z.1 ∧ y.2.1 = z.2.1 ∧
      y.2.2 = z.2.2+m*unitFee D m (width (addrBits I)) := by
  have add (u v r s t f g h : ℕ) (he : u = v+r) :
      u+s+t+f+g+h = v+s+t+f+g+h+r := by omega
  obtain ⟨he,hc⟩ := stage_eq q b B l ps hp ha hs a
  dsimp only [execute,StoredStage.execute]
  rw [he]
  exact ⟨rfl,rfl,add _ _ _ _ _ _ _ _ hc⟩

end DyadicRank.StoredOnce
