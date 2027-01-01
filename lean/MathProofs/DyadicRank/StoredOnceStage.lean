import MathProofs.DyadicRank.StoredSourceWrite

/-! A fixed program is staged from one immutable source image.
Only the residue width and the current prime affect its literals.
The record count includes the stop. -/
noncomputable section
namespace DyadicRank.StoredOnce
open Arena (narrow narrow_ok)
open Batch (bits)
open Tape (Code)
open Tape.Ram (addrBits prepareMinus SimpleCode)
open StoredSource (Saved scan scan_spec unitFee width)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] {D : ℕ} {src : Bank}

def stage (I : Type) [Fintype I] (D m q b B l : ℕ) (src a : Bank) :=
  let z := prepareMinus b q
  scan I D 0 B l m z.1 src m (narrow (bits m) 0) a z.2

theorem stage_eq (q b B l : ℕ) (ps : Code I) (hp : SimpleCode ps)
    (ha : 0+(ps.length+1)*width (addrBits I) < 2^D)
    (hs : Saved 0 (ps.length+1) src 0 ps) (a : Bank) :
    let m := ps.length+1
    let u := stage I D m q b B l src a
    let y := StoredStage.stage q b B l ps a
    u.1 = y.1 ∧ u.2 = y.2+m*unitFee D m (width (addrBits I)) := by
  let m := ps.length+1
  let i := narrow (bits m) 0
  let z := prepareMinus b q
  have hz : i.val = 0 := narrow_ok _ _ (by positivity)
  exact scan_spec ha B l z.1 ps i a z.2 (by rw [hz,Nat.zero_add])
    (by rw [hz]; exact hs) hp

end DyadicRank.StoredOnce
