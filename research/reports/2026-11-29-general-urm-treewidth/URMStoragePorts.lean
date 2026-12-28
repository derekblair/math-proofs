import URMStoragePush
import URMForkStepTurnControl
import URMSpindleSplit

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

/-- The flag, key and histogram ports are at their tops in
reading order. Use the same turning head twice. -/
def assemble (x : Strips) : Head × ℕ :=
  let a := Spindle.ForkStep.Turn.prepend ⟨x.key,[]⟩ ⟨[],[]⟩ ⟨x.coeff,[]⟩
  let b := Spindle.ForkStep.Turn.prepend ⟨x.flag,[]⟩ a.1 a.2.1
  (b.2.1,a.2.2+b.2.2)

theorem assemble_spec (x : Strips) :
    (assemble x).1.live = pack x ∧
      (assemble x).2 = 10*(x.key.length+x.flag.length)+4 := by
  let a := prepend ⟨x.key,[]⟩ ⟨[],[]⟩ ⟨x.coeff,[]⟩
  obtain ⟨empty,key,fee,_⟩ := prepend_spec ⟨x.key,[]⟩ ⟨[],[]⟩ ⟨x.coeff,[]⟩ rfl
  obtain ⟨_,out,paid,_⟩ := prepend_spec ⟨x.flag,[]⟩ a.1 a.2.1 empty
  unfold a at out paid
  constructor
  · simp only [assemble,Spindle.ForkStep.Turn.prepend_eq,out,key,pack,push_eq,emit_spec]
  · simp only [assemble,Spindle.ForkStep.Turn.prepend_eq,fee,paid]
    omega

def portCopy (xs : List Bool) :=
  Spindle.projectFork (Spindle.ForkStep.execute .copy ⟨xs,[]⟩ [] [] [])

theorem portCopy_eq (xs : List Bool) : portCopy xs = duplicate xs := by
  rw [portCopy,Spindle.ForkStep.execute_copy]
  exact Spindle.fork_project (fun _ x => x) ⟨xs,[]⟩ [] [] []

/-- Consume a clock already copied by the caller. Keep the
histogram on its source head. Pop the required bit, then prepend
the rest of the socket via the vacated saved head. -/
def replaceScore (u base row : List Bool) : Head × ℕ :=
  let x := Spindle.sliceHead ⟨u,[]⟩ ⟨base,[]⟩
  let a := Spindle.popZero ⟨row,[]⟩
  let z := Spindle.ForkStep.Turn.prepend a.head x.field.saved x.field.source
  let l := Spindle.drain x.flag
  let k := Spindle.drain x.field.ordered
  (z.2.1,x.work+a.work+z.2.2+l.2+k.2)

theorem replaceScore_spec (u base row : List Bool) :
    let z := replaceScore u base row
    let x := parts u base
    z.1.live = applyEdge u base row ∧
      z.2 ≤ 23*u.tail.tail.length+15+3+(10*row.tail.length+2)+
        (3*x.flag.length+1)+(3*x.key.length+1) := by
  let w := Spindle.sliceHead ⟨u,[]⟩ ⟨base,[]⟩
  obtain ⟨data,clean,cost,_⟩ := Spindle.sliceHead_spec ⟨u,[]⟩ ⟨base,[]⟩
  obtain ⟨_,tail,fee,_⟩ := Spindle.popZero_spec ⟨row,[]⟩
  obtain ⟨_,out,paid,_⟩ := prepend_spec (Spindle.popZero ⟨row,[]⟩).head
    w.field.saved w.field.source clean.2.1
  have a := (Spindle.drain_eq w.flag).2.1
  have b := (Spindle.drain_eq w.field.ordered).2.1
  rw [tail] at out paid
  change Spindle.strips w = parts u base at data
  have c : w.field.source.live = (parts u base).coeff := congrArg Strips.coeff data
  rw [c] at out
  unfold w at out paid a b data
  constructor
  · simp only [replaceScore,Spindle.ForkStep.Turn.prepend_eq,out,applyEdge,push_eq,emit_spec]
  · simp only [replaceScore,Spindle.ForkStep.Turn.prepend_eq,a,b,paid,← data,Spindle.strips]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.assemble_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.portCopy_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.replaceScore_spec
