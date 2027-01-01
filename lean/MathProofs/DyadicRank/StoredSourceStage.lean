import MathProofs.DyadicRank.StoredSourceReplay
import MathProofs.DyadicRank.StoredStageLoad

/-! Stage the source directly into the mutable frame bank.
Keep the packed source separate so a later round can reuse it. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (narrow narrow_ok)
open Batch (bits)
open Tape (Code)
open Tape.Ram (addrBits prepareMinus SimpleCode)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] {A k : ℕ} {d : Bank}

def charge (A n a : ℕ) := n*(writeFee A n (width a)+unitFee A n (width a))

def stage (A k q b B l : ℕ) (ps : Code I) (d a : Bank) :=
  let n := ps.length+1
  let i := narrow (bits n) 0
  let u := save A k n ps i d
  let z := prepareMinus b q
  let y := scan I A k B l n z.1 u.1 n i a z.2
  (u.1,y.1,u.2+y.2)

theorem stage_spec (q b B l : ℕ) (ps : Code I) (hp : SimpleCode ps)
    (ha : k+(ps.length+1)*width (addrBits I) < 2^A)
    (hd : k+(ps.length+1)*width (addrBits I) ≤ d.size) (a : Bank) :
    let n := ps.length+1
    let u := stage A k q b B l ps d a
    let y := StoredStage.stage q b B l ps a
    Window k (k+n*width (addrBits I)) d u.1 ∧ Saved k n u.1 0 ps ∧
      u.2.1 = y.1 ∧ u.2.2 = y.2+charge A n (addrBits I) := by
  let n := ps.length+1
  let i := narrow (bits n) 0
  let z := prepareMinus b q
  have hz : i.val = 0 := narrow_ok _ _ (by positivity)
  have hn : i.val+ps.length+1 = n := by rw [hz,Nat.zero_add]
  obtain ⟨hw,_,hx,hc⟩ := save_spec ha hd ps i hn
  obtain ⟨he,ht⟩ := scan_spec ha B l z.1 ps i a z.2 hn hx hp
  rw [hz] at hx
  have join (m x y z : ℕ) : m*x+(z+m*y) = z+m*(x+y) := by ring
  exact ⟨hw,hx,he,(congrArg₂ Nat.add hc ht).trans (join _ _ _ _)⟩

end DyadicRank.StoredSource
