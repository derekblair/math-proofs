import URMSpindleSplit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open Routing
open Memory.Frame (marks)

/-- Retain the entire answer. After extracting its score, release
both unused strips on the copy, including a test on each stop. -/
structure Target where
  answer : Head
  key : Head
  timer : Head
  work : ℕ

def targetHeads (s x : Head) : Target :=
  let y := copyHead x [] [] []
  let z := scoreHeads s y.made
  let a := drain z.output.flag
  let b := drain z.output.field.source
  ⟨y.kept,z.output.field.ordered,z.socket,y.work+z.work+a.2+b.2⟩

theorem targetHeads_spec (s x : Head) :
    let z := targetHeads s x
    let v := Raw.parts s.live x.live
    z.answer = x ∧ z.key.live = v.key ∧ z.timer = s ∧
      z.work ≤ forkFee x.live.length+Raw.splitFee s.live.length+
        (3*v.flag.length+1)+(3*v.coeff.length+1) := by
  let y := copyHead x [] [] []
  let z := scoreHeads s y.made
  obtain ⟨back,data,fee⟩ := copyHead_eq x [] [] []
  obtain ⟨timer,out,_,_,_,paid,_⟩ := scoreHeads_spec s y.made
  change y.made.live = x.live at data
  rw [data] at out
  have a := congrArg Strips.flag out
  have b := congrArg Strips.coeff out
  have c := (drain_eq z.output.flag).2.1
  have d := (drain_eq z.output.field.source).2.1
  change z.output.flag.live = _ at a
  change z.output.field.source.live = _ at b
  rw [a] at c
  rw [b] at d
  refine ⟨back,congrArg Strips.key out,timer,?_⟩
  change (copyHead x [] [] []).work+z.work+(drain z.output.flag).2+
    (drain z.output.field.source).2 ≤ _
  rw [fee,c,d]
  change z.work ≤ Raw.splitFee s.live.length at paid
  omega

theorem targetHeads_le {n m : ℕ} (x : Cell n m) :
    (targetHeads ⟨marks (2+(n+1)),[]⟩ ⟨record (cellLayout n m) x,[]⟩).work ≤
      forkFee (cellBits n m)+Raw.splitFee (2+(n+1))+(3*cellBits n m+2) := by
  have h := (targetHeads_spec ⟨marks (2+(n+1)),[]⟩
    ⟨record (cellLayout n m) x,[]⟩).2.2.2
  simp only [Extent.marks_length,record_length,Raw.parts_eq,splitCell,
    List.length_cons,List.length_nil,List.length_ofFn] at h
  unfold cellBits at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.targetHeads_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.targetHeads_le
