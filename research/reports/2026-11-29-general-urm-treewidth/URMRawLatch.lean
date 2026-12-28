import URMRawRecord
import URMSpindleSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)

structure Latch where
  hit : Option (List Bool)
  head : Cursor
  timer : List Bool
  reads : ℕ

def keep : Bool → Option (List Bool) → List Bool → Option (List Bool)
  | true, none, xs => some xs
  | _, old, _ => old

/-- Take the first selected word as a whole. Later words are
read and discarded. No row is decoded during the pass. -/
def gather : List Bool → List Bool → Cursor → Option (List Bool) → ℕ → Latch
  | [], u, h, old, r => ⟨old,h,u,r⟩
  | b::bs, u, h, old, r =>
    let w := Spindle.read u h
    gather bs w.timer w.head (keep b old w.bits) (r+w.reads)

theorem locked (bs u : List Bool) (h : Cursor) (xs : List Bool) (r : ℕ) :
    (gather bs u h (some xs) r).hit = some xs := by
  induction bs generalizing u h r with
  | nil => rfl
  | cons b bs ih => cases b <;> simp only [gather,keep,ih]

theorem gather_spec (k d : ℕ) (a : Bus k) (h : Cursor) (old : Option (List Bool)) (r : ℕ) :
    let z := gather (List.ofFn a) (marks d) h old r
    home z.head = home h ∧ z.timer = marks d ∧ z.reads = r+k*d := by
  induction k generalizing h old r with
  | zero => simp only [List.ofFn_zero,gather,zero_mul,add_zero,and_self]
  | succ k ih =>
    have t := ih (fun i => a i.succ) (draw d h).2
      (keep (a 0) old (List.ofFn (draw d h).1)) (r+d)
    have back : home (draw d h).2 = home h := by
      rw [home_eq,home_eq,(HeadTape.draw_spec d h).2.2.1]
    simp only [List.ofFn_succ,gather,Spindle.read_eq,field_eq]
    exact ⟨t.1.trans back,t.2.1,t.2.2.trans (by rw [Nat.succ_mul]; omega)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.locked
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.gather_spec
