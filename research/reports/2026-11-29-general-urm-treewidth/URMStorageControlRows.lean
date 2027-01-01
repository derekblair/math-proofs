import URMStorageControlRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

def pending (r : Head) (v : Held) := Node.next r v.lock v.data.field v.data.stack

theorem last_phase {s t : Spindle.State} {j k : ℕ} (h : Spindle.Trace s j k t) :
    t.phase = .done := by
  induction h with
  | stop _ eq => exact eq
  | @tick _ _ _ _ _ _ ih => exact ih

theorem row_path (b : Bool) (xs f : List Bool) (v : Held) :
    Path (pending ⟨b::xs,f⟩ v) v.data.work
      (pending ⟨xs,b::f⟩ (nextRow b v)) (nextRow b v).data.work := by
  let r : Head := ⟨xs,b::f⟩
  let l := v.lock || b
  let take := b && !v.lock
  let a := Spindle.run v.data.field
  have h : move (pending ⟨b::xs,f⟩ v) =
      some (6,.reading r l take v.data.field v.data.stack) := rfl
  have tr := Spindle.run_trace v.data.field
  have x := reading_path r l take v.data.stack tr (v.data.work+6)
  have y := pick_path r l take a.1 (last_phase tr) a.1.ordered v.data.stack
    (v.data.work+6+a.2)
  exact Path.tick h (x.join y)

def retiring (r : Head) (v : Held) := Node.rewind r v.lock v.data.field v.data.stack

theorem rows_path (xs f : List Bool) (v : Held) :
    let z := scanRows xs f v
    Path (pending ⟨xs,f⟩ v) v.data.work (retiring z.1 z.2) z.2.data.work := by
  induction xs generalizing f v with
  | nil =>
    have h : move (pending ⟨[],f⟩ v) = some (1,retiring ⟨[],f⟩ v) := rfl
    exact Path.tick h (Path.stop _ _)
  | cons b xs ih =>
    exact (row_path b xs f v).join (ih (b::f) (nextRow b v))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.last_phase
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.row_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.rows_path
