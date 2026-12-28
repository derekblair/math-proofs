import MathProofs.DyadicRank.StoredFileSeed
import MathProofs.DyadicRank.StoredFileRise
import MathProofs.DyadicRank.StoredFileLower
import MathProofs.DyadicRank.StoredBatchExecute

/-! Both passes use one file slice. Reset it to the one-hot seed
after saving every required primal value on the record bank. -/
noncomputable section
namespace DyadicRank.StoredFile
open Arena (narrow)
open Batch (bits)
open Cache.Slots (transfer)
open Tape (Code)
open Tape.Ram (addrBits)
open StoredRam (stage)
open StoredBatch.Packed (port stop load)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] [DecidableEq I] {A k b : ℕ} {d : Bank}

def cost (A m N b : ℕ) := (2*N+3*m+6*(m+1))*port A N b

def execute (A k b q B l : ℕ) (ps : Code I) (j : I) (x : I → ℕ) (d a : Bank) :=
  let n := ps.length+1
  let m := stage q b ps
  let u := load B l n m.1 a
  let s := init A k b x d
  let z := rise I A k b q B l n n s.1 u.1 (narrow (bits n) 0)
  let v := init A k b (fun i => if i = j then 1 else 0) z.file
  let y := lower I A k b q B l n z.bank (n+1) z.pos v.1
  (y.1,z.bank,m.2+u.2+s.2+z.cost+v.2+y.2+2*Fintype.card I*transfer (addrBits I) b)

set_option maxHeartbeats 1800000 in
theorem execute_eq (ha : stop k (Fintype.card I) b < 2^A)
    (hd : stop k (Fintype.card I) b ≤ d.size)
    (q B l : ℕ) (ps : Code I) (j : I) (x : I → ℕ) (a : Bank) :
    let z := execute A k b q B l ps j x d a
    let y := StoredBatch.Packed.execute q b B l ps j x a
    Image I k z.1 y.1 ∧ Window k (stop k (Fintype.card I) b) d z.1 ∧ z.2.1 = y.2.1 ∧
      z.2.2 ≤ y.2.2+cost A (ps.length+1) (Fintype.card I) b := by
  let n := ps.length+1
  let m := stage q b ps
  let u := load B l n m.1 a
  let s := init A k b x d
  let z := rise I A k b q B l n n s.1 u.1 (narrow (bits n) 0)
  obtain ⟨hi,hw,hc⟩ := init_spec x ha hd
  obtain ⟨hr,hu,hb,hp,ht⟩ := rise_spec hi ha q B l n n u.1 (narrow (bits n) 0)
  obtain ⟨hv,hy,he⟩ := init_spec (fun i => if i = j then 1 else 0) ha hr.room
  obtain ⟨hf,hg,hl⟩ := lower_spec hv ha q B l n z.bank (n+1) z.pos
  dsimp only [execute,StoredBatch.Packed.execute,cost]
  rw [← hb,← hp]
  refine ⟨hf,((hw.trans hu).trans hy).trans hg,rfl,?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hc.le) ht) he.le) hl) _).trans_eq
    (by ring)

end DyadicRank.StoredFile
