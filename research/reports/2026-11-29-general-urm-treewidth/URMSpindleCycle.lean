import URMSpindleTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- The stack contains all complete words, newest bit first.
The historical work counter is uninspected. -/
structure Pack where
  field : State
  stack : Head
  work : ℕ

def size (v : Pack) := footprint v.field+cells v.stack

def linked (v : Pack) (d : ℕ) (h : Cursor) (xs : List Bool) :=
  armed v.field ∧ v.field.timer.live = Memory.Frame.marks d ∧
    cursor v.field = h ∧ v.stack.live = xs

/-- A fresh live region needs no clearing of cells beyond its top. -/
def load (timer source : Head) (f g x y z : List Bool) : Pack :=
  ⟨⟨.gather,timer,source,⟨[],f⟩,⟨[],g⟩,⟨[],x⟩,⟨[],y⟩⟩,⟨[],z⟩,0⟩

theorem load_linked (timer source : Head) (f g x y z : List Bool) {d : ℕ}
    (h : timer.live = Memory.Frame.marks d) :
    linked (load timer source f g x y z) d ⟨[],source.live⟩ [] :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,h,rfl,rfl⟩

/-- Swap the two timer roles. Keep all source, scratch and
output heads at their returned positions. Charge the successful
observation on the separate row tape here. -/
def restart (u : State) (y : Head) : State :=
  ⟨.gather,u.renewed,u.source,u.saved,u.timer,u.held,y⟩

def cycle (v : Pack) : Pack :=
  let z := run v.field
  let a := turn z.1.ordered v.stack
  ⟨restart z.1 a.src,a.dst,v.work+3+z.2+a.work⟩

theorem restart_space (u : State) (y : Head) (e : cells y = cells u.ordered) :
    footprint (restart u y) = footprint u := by
  simp only [footprint,restart,e]
  omega

theorem cycle_spec {v : Pack} {d : ℕ} {h : Cursor} {xs : List Bool}
    (ok : linked v d h xs) :
    let x := HeadTape.draw d h
    linked (cycle v) d x.2 ((List.ofFn x.1).reverse ++ xs) ∧
      (cycle v).work ≤ v.work+(22*d+6) ∧ size (cycle v) ≤ size v+5*d := by
  obtain ⟨ready,t,pos,stk⟩ := ok
  obtain ⟨clean,val,fee⟩ := reuse v.field ready
  rw [t,pos,field_eq] at val
  have back := congrArg Slice.head val
  have renewed := congrArg Slice.timer val
  have bits := congrArg Slice.bits val
  dsimp only [observe] at back renewed bits
  obtain ⟨empty,out,paid,src,dst⟩ := turn_eq (run v.field).1.ordered v.stack
  rw [bits,stk] at out
  rw [bits,List.length_ofFn] at paid dst
  rw [t,Extent.marks_length] at fee
  refine ⟨⟨⟨rfl,clean.2.1,clean.2.2,empty⟩,renewed,back,out⟩,?_,?_⟩
  · simp only [cycle,paid]
    omega
  · have sp := reuse_space v.field ready (remaining v.field)
    rw [trace_end (run_trace v.field),t,Extent.marks_length] at sp
    simp only [size,cycle,restart_space _ _ src]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.load_linked
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.restart_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.cycle_spec
