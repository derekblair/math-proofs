import MathProofs.DyadicRank.StoredSourceStage
import MathProofs.DyadicRank.StoredStageExecute

/-! Each prime can overwrite a different prefix of the source.
All work after staging uses exactly the same two mutable banks. -/
noncomputable section
namespace DyadicRank.StoredSource
open Arena (narrow)
open Batch (bits)
open Cache.Slots (transfer)
open Tape (Code)
open Tape.Ram (addrBits SimpleCode)
open StoredFile (init rise lower)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [Fintype I] [DecidableEq I] {D h : ℕ} {src : Bank}

def execute (D h A k b q B l : ℕ) (ps : Code I) (j : I) (x : I → ℕ) (src d a : Bank) :=
  let n := ps.length+1
  let u := stage D h q b B l ps src a
  let s := init A k b x d
  let z := rise I A k b q B l n n s.1 u.2.1 (narrow (bits n) 0)
  let v := init A k b (fun i => if i = j then 1 else 0) z.file
  let y := lower I A k b q B l n z.bank (n+1) z.pos v.1
  (u.1,y.1,z.bank,u.2.2+s.2+z.cost+v.2+y.2+2*Fintype.card I*transfer (addrBits I) b)

set_option maxHeartbeats 1200000 in
theorem execute_eq (A k b q B l : ℕ) (ps : Code I) (hp : SimpleCode ps)
    (ha : h+(ps.length+1)*width (addrBits I) < 2^D)
    (hd : h+(ps.length+1)*width (addrBits I) ≤ src.size)
    (j : I) (x : I → ℕ) (d a : Bank) :
    let y := execute D h A k b q B l ps j x src d a
    let z := StoredStage.execute A k b q B l ps j x d a
    y.1.size = src.size ∧ y.2.1 = z.1 ∧ y.2.2.1 = z.2.1 ∧
      y.2.2.2 = z.2.2+charge D (ps.length+1) (addrBits I) := by
  have add (u v r s t f g m : ℕ) (he : u = v+r) :
      u+s+t+f+g+m = v+s+t+f+g+m+r := by omega
  obtain ⟨hw,_,he,hc⟩ := stage_spec q b B l ps hp ha hd a
  dsimp only [execute,StoredStage.execute]
  rw [he]
  exact ⟨hw.size,rfl,rfl,add _ _ _ _ _ _ _ _ hc⟩

end DyadicRank.StoredSource
