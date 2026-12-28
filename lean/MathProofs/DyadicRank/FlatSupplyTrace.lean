import MathProofs.DyadicRank.FlatSupplyOpen
import MathProofs.DyadicRank.FlatBound

/-! Provision and play without any supplied array. Multiply the
editor probes by a bit transfer price including its A-bit address.
The provision charge already includes all allocation transfers. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A k m c : ℕ}

def execute (A k m c : ℕ) (ops : List Op) : (Bool × Memory A) × ℕ × ℕ :=
  let r := obtainBank (empty A) k m c
  match r.1.1 with
  | none => ((false,r.1.2),r.2,0)
  | some _ =>
    let b := r.1.2
    let t := play k m c b.data ops
    ((t.1.1,{b with data := t.1.2}),setup A k m c + bill b,t.2)

theorem execute_reject (hs : 2^A ≤ stop k m c) (ops : List Op) :
    execute A k m c ops = ((false,empty A),reserveFee A k m c,0) := by
  simp only [execute,reject _ hs]

theorem execute_spec (hs : stop k m c < 2^A) (ops : List Op) :
    let t := execute A k m c ops
    let b := t.1.2
    let a := (boot m c).1
    (t.1.1 = true ↔ accepts a ops) ∧ Sized b (stop k m c) ∧
      Image k (run a ops) b.data ∧
      t.2.1 = setup A k m c + bill b ∧ t.2.2 = probes a ops ∧
      t.2.1 + (A+2)*t.2.2 ≤ setup A k m c + (10*A+18)*stop k m c +
        (A+2)*(ops.length*editLimit m c) := by
  obtain ⟨he,h,g,_,hu⟩ := supply hs
  obtain ⟨ha,hp,e⟩ := g.play_spec ops
  simp only [execute,he]
  refine ⟨ha,h.update _ e.frame.size,e.image,rfl,hp,Nat.add_le_add hu ?_⟩
  rw [hp]
  exact Nat.mul_le_mul_left _ (probes_le g.fits ops)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
