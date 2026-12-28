import URMEmitPorts
import URMSpindleTurn
import URMNeedleSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open Sequential.HeadTape (Cursor draw draw_spec)
open Sequential.Serial.Ribbon

def fresh (s : Spindle.State) := s.renewed.free = [] ∧ s.ordered.free = []

theorem fresh_step (s : Spindle.State) (h : fresh s) : fresh (Spindle.step s) := by
  obtain ⟨p,⟨xs,g⟩,r,w,k,⟨ys,f⟩,y⟩ := s
  obtain ⟨a,b⟩ := h
  change k.free = [] at a
  change y.free = [] at b
  cases p with
  | done => exact ⟨a,b⟩
  | gather =>
    cases xs <;> simp [fresh,Spindle.step,getBit,putBit,a,b]
  | deliver =>
    cases ys <;> simp [fresh,Spindle.step,getBit,putBit,a,b]

theorem fresh_end {s v : Spindle.State} {j w : ℕ} (tr : Spindle.Trace s j w v) (h : fresh s) :
    fresh v := by
  induction tr with
  | stop => exact h
  | tick s _ _ ih => exact ih (fresh_step s h)

def blank : Head := ⟨[],[]⟩

def startField (t x y : Head) : Spindle.State := ⟨.gather,t,x,y,blank,blank,blank⟩

def getField (t x y : Head) := Spindle.Needle.execute (startField t x y)

theorem getField_eq (t x y : Head) : getField t x y = Spindle.run (startField t x y) :=
  Spindle.Needle.execute_eq _

theorem same_head (h : Head) (xs : List Bool) (a : h.live = xs) (b : h.free = []) :
    h = ⟨xs,[]⟩ := by
  rw [← a,← b]

/-- The next operation can use both output heads in place. In
particular there is no new timer made from a measured length. -/
theorem getField_spec {b : ℕ} (t x y : Head) (ht : t.live = marks b) :
    let z := getField t x y
    let d := draw b ⟨y.live,x.live⟩
    z.1.renewed = ⟨marks b,[]⟩ ∧ z.1.ordered = ⟨List.ofFn d.1,[]⟩ ∧
      Spindle.cursor z.1 = d.2 ∧ z.2 ≤ 17*b+2 := by
  let s := startField t x y
  have timer : s.timer.live = marks b := ht
  obtain ⟨_,val,fee⟩ := Spindle.reuse s ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨a,c⟩ := fresh_end (Spindle.run_trace s) ⟨rfl,rfl⟩
  rw [timer,Sequential.Serial.Ribbon.field_eq] at val
  rw [timer,marks,List.length_replicate] at fee
  simp only [getField_eq]
  exact ⟨same_head (Spindle.run s).1.renewed _ (congrArg Slice.timer val) a,
    same_head (Spindle.run s).1.ordered _ (congrArg Slice.bits val) c,
    congrArg Slice.head val,fee⟩

theorem getField_space {b : ℕ} (t x y : Head) (ht : t.live = marks b) (i : ℕ) :
    Spindle.footprint (Spindle.after i (startField t x y)) ≤ cells t+cells x+cells y+4*b := by
  have h := Spindle.reuse_space (startField t x y) ⟨rfl,rfl,rfl,rfl⟩ i
  simpa only [Spindle.footprint,startField,show cells blank = 0 from rfl,
    add_zero,ht,marks,List.length_replicate] using h

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.fresh_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.fresh_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.same_head
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.getField_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.getField_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.getField_space
