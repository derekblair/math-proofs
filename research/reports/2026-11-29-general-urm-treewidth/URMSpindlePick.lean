import URMSpindlePickTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- The selector costs three for its successful pop and three
for the latch logic. Both branches clear the entire ordered tape. -/
def pickCycle (take : Bool) (v : Pack) : Pack :=
  let z := run v.field
  let a := pickTurn take z.1.ordered v.stack
  ⟨restart z.1 a.src,a.dst,v.work+6+z.2+a.work⟩

theorem pickCycle_spec (take : Bool) {v : Pack} {d : ℕ} {h : Cursor} {xs : List Bool}
    (ok : linked v d h xs) :
    let x := HeadTape.draw d h
    linked (pickCycle take v) d x.2 (if take then (List.ofFn x.1).reverse ++ xs else xs) ∧
      (pickCycle take v).work ≤ v.work+(22*d+9) ∧
      size (pickCycle take v) ≤ size v+5*d := by
  obtain ⟨ready,t,pos,stk⟩ := ok
  obtain ⟨clean,val,fee⟩ := reuse v.field ready
  rw [t,pos,field_eq] at val
  have back := congrArg Slice.head val
  have renewed := congrArg Slice.timer val
  have bits := congrArg Slice.bits val
  dsimp only [observe] at back renewed bits
  obtain ⟨empty,out,paid,src,dst⟩ := pickTurn_spec take (run v.field).1.ordered v.stack
  rw [bits,stk] at out
  rw [bits,List.length_ofFn] at paid dst
  rw [t,Extent.marks_length] at fee
  refine ⟨⟨⟨rfl,clean.2.1,clean.2.2,empty⟩,renewed,back,out⟩,?_,?_⟩
  · simp only [pickCycle]
    omega
  · have sp := reuse_space v.field ready (remaining v.field)
    rw [trace_end (run_trace v.field),t,Extent.marks_length] at sp
    simp only [size,pickCycle,restart_space _ _ src]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.pickCycle_spec
