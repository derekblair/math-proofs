import URMEmitFetch
import URMForkStepTurn

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

open Sequential.HeadTape (Cursor draw draw_spec contents)
open Sequential.Serial.Ribbon

structure Staged where
  timer : Head
  active : Head
  used : Head
  source : Head
  work : ℕ

def nextField (u : Spindle.State) := getField u.renewed u.source u.saved

/-- Save the two masks in one traversal of the payload prefix.
The reverse transfer goes directly back onto the vacated source. -/
def stage (t x : Head) : Staged :=
  let a := getField t x blank
  let c := nextField a.1
  let r := Spindle.ForkStep.Turn.transfer c.1.saved c.1.source
  ⟨c.1.renewed,a.1.ordered,c.1.ordered,r.dst,a.2+c.2+r.work⟩

theorem second_field {b : ℕ} (t x : Head) (ht : t.live = marks b) :
    let h : Cursor := ⟨[],x.live⟩
    let a := getField t x blank
    let c := nextField a.1
    c.1.renewed = ⟨marks b,[]⟩ ∧
      c.1.ordered = ⟨List.ofFn (draw b (draw b h).2).1,[]⟩ ∧
      Spindle.cursor c.1 = (draw b (draw b h).2).2 ∧ c.2 ≤ 17*b+2 := by
  let a := (getField t x blank).1
  obtain ⟨renewed,_,pos,_⟩ := getField_spec t x blank ht
  have clock : a.renewed.live = marks b := congrArg Head.live renewed
  have next := getField_spec a.renewed a.source a.saved clock
  change Spindle.cursor a = (draw b ⟨[],x.live⟩).2 at pos
  rw [Spindle.cursor] at pos
  rw [pos] at next
  exact next

theorem saved_size {b : ℕ} (t x : Head) (ht : t.live = marks b) :
    (nextField (getField t x blank).1).1.saved.live.length ≤ 2*b := by
  let h : Cursor := ⟨[],x.live⟩
  let c := (nextField (getField t x blank).1).1
  change (Spindle.cursor c).saved.length ≤ 2*b
  have pos : Spindle.cursor c = (draw b (draw b h).2).2 := (second_field t x ht).2.2.1
  rw [pos]
  have small := (draw_spec b h).2.2.2
  have big := (draw_spec b (draw b h).2).2.2.2
  change (draw b h).2.saved.length ≤ 0+b at small
  omega

theorem stage_spec {b : ℕ} (t x : Head) (ht : t.live = marks b) :
    let z := stage t x
    let h : Cursor := ⟨[],x.live⟩
    z.timer = ⟨marks b,[]⟩ ∧ z.active = ⟨List.ofFn (draw b h).1,[]⟩ ∧
      z.used = ⟨List.ofFn (draw b (draw b h).2).1,[]⟩ ∧
      z.source.live = x.live ∧ z.work ≤ 44*b+5 := by
  obtain ⟨_,first,_,p⟩ := getField_spec t x blank ht
  obtain ⟨timer,second,pos,q⟩ := second_field t x ht
  let a := getField t x blank
  let c := nextField a.1
  let h : Cursor := ⟨[],x.live⟩
  obtain ⟨_,back,fee,_,_⟩ := Spindle.turn_eq c.1.saved c.1.source
  have full : contents (Spindle.cursor c.1) = x.live := by
    change Spindle.cursor c.1 = (draw b (draw b h).2).2 at pos
    rw [pos,(draw_spec b (draw b h).2).2.2.1,(draw_spec b h).2.2.1] <;> rfl
  simp only [stage,Spindle.ForkStep.Turn.transfer_eq]
  refine ⟨timer,first,second,back.trans full,?_⟩
  have le : c.1.saved.live.length ≤ 2*b := saved_size t x ht
  change a.2 ≤ 17*b+2 at p
  change c.2 ≤ 17*b+2 at q
  change a.2+c.2+(Spindle.turn c.1.saved c.1.source).work ≤ 44*b+5
  rw [fee]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.second_field
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.saved_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit.stage_spec
