import URMStorageControlRows

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

theorem rewind_path (r : Head) (l : Bool) (s : Spindle.State)
    (w src dst : Head) (p : ℕ) :
    let a := Spindle.turn src dst
    Path (.rewind r l {s with saved := src,source := dst} w) p
      (.output r l {s with saved := a.src,source := a.dst} w ⟨[],[]⟩) (p+a.work) := by
  obtain ⟨xs,f⟩ := src
  induction xs generalizing f dst p with
  | nil =>
    have h : move (.rewind r l {s with saved := ⟨[],f⟩,source := dst} w) =
        some (1,.output r l {s with saved := ⟨[],f⟩,source := dst} w ⟨[],[]⟩) := rfl
    exact Path.tick h (Path.stop _ _)
  | cons b xs ih =>
    have h : move (.rewind r l {s with saved := ⟨b::xs,f⟩,source := dst} w) =
        some (5,.rewind r l {s with saved := ⟨xs,b::f⟩,source := putBit b dst} w) := rfl
    have a := ih (f := b::f) (dst := putBit b dst) (p := p+5)
    simp only [add_assoc] at a
    exact Path.tick h a

theorem output_path (r : Head) (l : Bool) (s : Spindle.State) (w dst : Head) (p : ℕ) :
    let a := Spindle.turn w dst
    Path (.output r l s w dst) p (.halt r l s a.src a.dst) (p+a.work) := by
  obtain ⟨xs,f⟩ := w
  induction xs generalizing f dst p with
  | nil =>
    have h : move (.output r l s ⟨[],f⟩ dst) = some (1,.halt r l s ⟨[],f⟩ dst) := rfl
    exact Path.tick h (Path.stop _ _)
  | cons b xs ih =>
    have h : move (.output r l s ⟨b::xs,f⟩ dst) =
        some (5,.output r l s ⟨xs,b::f⟩ (putBit b dst)) := rfl
    have a := ih (f := b::f) (dst := putBit b dst) (p := p+5)
    simp only [add_assoc] at a
    exact Path.tick h a

theorem settle_path (r : Head) (v : Held) :
    let z := Spindle.settle v.data ⟨[],[]⟩
    Path (retiring r v) v.data.work (.halt r v.lock z.1.field z.1.stack z.2) z.1.work := by
  let s := v.data.field
  let a := Spindle.turn s.saved s.source
  have h := rewind_path r v.lock s v.data.stack s.saved s.source v.data.work
  exact h.join (output_path r v.lock {s with saved := a.src,source := a.dst}
    v.data.stack ⟨[],[]⟩ (v.data.work+a.work))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.rewind_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.output_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.settle_path
