import URMStorageControl

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- Lift the complete six-head field trace, retaining the two
control bits and the unconsumed selectors at every transition. -/
theorem reading_path (r : Head) (l take : Bool) (w : Head)
    {s t : Spindle.State} {j k : ℕ} (h : Spindle.Trace s j k t) (p : ℕ) :
    Path (.reading r l take s w) p (.reading r l take t w) (p+k) := by
  induction h generalizing p with
  | stop => rw [add_zero]; exact Path.stop _ _
  | @tick s _ _ _ _ _ ih =>
    have ne : s.phase ≠ .done := by assumption
    have a : move (.reading r l take s w) =
        some (Spindle.charge s,.reading r l take (Spindle.step s) w) := by
      simp only [move,ne,if_false]
    rw [← add_assoc]
    exact Path.tick a (ih _)

/-- Moving the selected row needs five units per bit. Discarding
a row needs three. Both paths end with the same timer exchange. -/
theorem pick_path (r : Head) (l take : Bool) (s : Spindle.State)
    (done : s.phase = .done) (src w : Head) (p : ℕ) :
    let a := Spindle.pickTurn take src w
    Path (.reading r l take {s with ordered := src} w) p
      (.next r l (Spindle.restart s a.src) a.dst) (p+a.work) := by
  obtain ⟨xs,f⟩ := src
  induction xs generalizing f w p with
  | nil =>
    have h : move (.reading r l take {s with ordered := ⟨[],f⟩} w) =
        some (1,.next r l (Spindle.restart s ⟨[],f⟩) w) := by
      simp only [move,done,if_true,getBit,Spindle.restart]
    cases take <;> exact Path.tick h (Path.stop _ _)
  | cons b xs ih =>
    cases take with
    | false =>
      have h : move (.reading r l false {s with ordered := ⟨b::xs,f⟩} w) =
          some (3,.reading r l false {s with ordered := ⟨xs,b::f⟩} w) := by
        simp only [move,done,if_true,getBit,Bool.false_eq_true,if_false]
      have a := ih (f := b::f) (w := w) (p := p+3)
      simp only [add_assoc] at a
      exact Path.tick h a
    | true =>
      have h : move (.reading r l true {s with ordered := ⟨b::xs,f⟩} w) =
          some (5,.reading r l true {s with ordered := ⟨xs,b::f⟩} (putBit b w)) := by
        simp only [move,done,if_true,getBit]
      have a := ih (f := b::f) (w := putBit b w) (p := p+5)
      simp only [add_assoc] at a
      exact Path.tick h a

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.reading_path
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.pick_path
