import MathProofs.DyadicRank.FlatSupplyOpen
import MathProofs.DyadicRank.FlatRelocate
import MathProofs.DyadicRank.FlatRelocateGate

/-! First check the old directory and live length, then try the new
address width. Either failure returns an empty destination. The caller
still has the original bank and all its addresses. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
variable {A B k m c s d : ℕ} {a : Pool m c} {b : Memory A}

def migrate (B k m c s d : ℕ) (b : Memory A) : (Bool × Memory B) × ℕ × ℕ :=
  let g := moveGate A k m c s d b.data
  if g.1 then
    let r := obtainBank (empty B) 0 s d
    match r.1.1 with
    | none => ((false,r.1.2),g.2.1,g.2.2+r.2)
    | some _ =>
      let u := r.1.2
      let t := relocate k m c 0 s d b.data u.data
      ((true,{u with data := t.1}),g.2.1+t.2,g.2.2+setup B 0 s d+bill u)
  else ((false,empty B),g.2)

theorem Ready.stop_lt (hb : Ready b) (h : Image k a b.data) : stop k m c < 2^A :=
  (h.space.trans_eq hb.size).trans_lt b.cap.isLt

theorem migrate_skip (hb : Ready b) (h : Image k a b.data)
    (hf : ¬ (m ≤ s ∧ a.pos m ≤ d)) (B : ℕ) :
    migrate B k m c s d b = ((false,empty B),gateBill A m c s d) := by
  simp only [migrate,h.moveGate_eq (hb.stop_lt h),decide_eq_true_eq,ite_eq_right hf]

theorem migrate_overflow (hb : Ready b) (h : Image k a b.data)
    (hf : m ≤ s ∧ a.pos m ≤ d) (hz : 2^B ≤ stop 0 s d) :
    let g := gateBill A m c s d
    migrate B k m c s d b = ((false,empty B),g.1,g.2+reserveFee B 0 s d) := by
  simp only [migrate,h.moveGate_eq (hb.stop_lt h),decide_eq_true_eq,ite_eq_left hf,reject _ hz]

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
