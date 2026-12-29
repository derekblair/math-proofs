import MathProofs.DyadicRank.StoredNumberPorts

/-! Only the external naming changes. The frame and register sweeps
still use their original physical banks. Match them with the reference
execution on permuted registers and account for both seed passes. -/
noncomputable section
namespace DyadicRank.StoredNumber
open Arena (narrow)
open Batch (bits)
open StoredJet (Site)
open Tape.Formula (slot)
open Tape.Words (regs)
open Cache.Slots (transfer)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p k : ℕ}

def startup (n p k : ℕ) := Fintype.card (Reg n p k)*(backFee n p k+hotFee n p k)

def execute (D m A b q B : ℕ) (x : Reg n p k → ℕ) (src d a : Bank) :=
  let t := StoredOnce.stage (Reg n p k) D m q b B 0 src a
  let s := init A b x d
  let z := StoredFile.rise (Reg n p k) A 0 b q B 0 m m s.1 t.1 (narrow (bits m) 0)
  let v := reset n p k A b z.file
  let y := StoredFile.lower (Reg n p k) A 0 b q B 0 m z.bank (m+1) z.pos v.1
  (y.1,z.bank,t.2+s.2+z.cost+v.2+y.2+2*Fintype.card (Reg n p k)*transfer (width n p k) b)

set_option maxHeartbeats 1200000 in
theorem execute_eq (D m A b q B : ℕ) (x : Reg n p k → ℕ) (src d a : Bank) :
    let e := perm n p k
    let r := e (slot (Site n p) k 0)
    let u := execute D m A b q B x src d a
    let y := StoredOnce.execute D m A 0 b q B 0 r (move e x) src d a
    u.1 = y.1 ∧ u.2.1 = y.2.1 ∧ u.2.2 = y.2.2 + startup n p k := by
  have add (t s z v y w N c h : ℕ) :
      t+(s+N*c)+z+(v+N*h)+y+w = t+s+z+v+y+w+N*(c+h) := by ring
  simp only [execute,StoredOnce.execute,init_eq,reset_eq,startup,width]
  <;> exact ⟨by trivial,by trivial,add _ _ _ _ _ _ _ _ _⟩

theorem move_regs (q : ℕ) (x : Reg n p k → ZMod q) :
    move (perm n p k) (regs x) = regs (move (perm n p k) x) := rfl

end DyadicRank.StoredNumber
