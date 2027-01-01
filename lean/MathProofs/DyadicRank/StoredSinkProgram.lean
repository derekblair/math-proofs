import MathProofs.DyadicRank.StoredSinkNet
import MathProofs.DyadicRank.StoredNetProgram

/-! Finish a scalar net in the same open bank. Two instructions
copy its answer to scratch zero before the stop. The net's validity
and length bound suffice for a replayable image. -/
noncomputable section
namespace DyadicRank.StoredSink
open Arena (narrow)
open Batch (bits)
open Tape (Formula)
open Tape.Formula (slot)
open StoredJet (Site)
open StoredNet (Net program)
open StoredNumber (width translated)
open StoredSource (capacity Saved)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I K : Type} {n p L : ℕ} {a : Net (Site n p) Unit} {d : Bank}

def scalar (a : Formula I) : Writer (StoredNet.scalar a) :=
  table (fun _ : Unit => a)

def Writer.plus {a b : Net I Unit} (v : Writer a) (w : Writer b) : Writer (StoredNet.plus a b) :=
  (v.both w).seq (scalar StoredNet.joinGate)

def complete (L : ℕ) (v : Writer a) (d : Bank) : State (L+1) :=
  let A := bits (capacity n p L)
  let x : State (L+1) := ⟨d,narrow (bits (L+1)) 0,0⟩
  let y := v.run A 1 (k := a.cost) (n := n) (p := p) Sum.inl x
  let i := slot (Site n p) a.cost 0
  let j := slot (Site n p) a.cost (1+a.pos ())
  finish A (width n p a.cost) (send A i (.mul i j) (send A i (.const 1) y))

theorem complete_eq (L : ℕ) (v : Writer a) (d : Bank) :
    complete L v d = prepare L (program a) d := by
  dsimp only [prepare,emit,program]
  rw [v.sound]
  rfl

theorem complete_spec [CommRing K] (v : Writer a) (ha : a.Valid K)
    (hl : a.cost+2 ≤ L) (hd : capacity n p L ≤ d.size) :
    let u := complete L v d
    let m := a.cost+2+1
    Window 0 (0+m*StoredSource.width (width n p a.cost)) d u.bank ∧
    Saved 0 m u.bank 0 (translated (program a)).code ∧
    u.pos.val = m ∧ u.cost ≤ price n p L := by
  obtain ⟨_,_,he,hk⟩ := StoredNet.program_spec a ha (fun _ => 0)
  have h := prepare_spec (program a) (he.trans_le hl) (hk.trans_le (by omega)) hd
  dsimp only at h ⊢
  rw [he] at h
  rw [complete_eq]
  exact h

end DyadicRank.StoredSink
