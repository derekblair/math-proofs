import URMAllocationStamp
import URMDirectInput
import URMForkStepTurn
import URMRibbonMeasure

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source
open Returns (Head putBit)
open Sequential.Serial.Memory.Frame (rev_marks)
open Sequential.Serial.Ribbon
open Linker.Allocation.Stamp (placed placed_one placed_append)
open KeyBits (tag tag_length)

/-- Identify the *actual* head after a turn, including the unspent
part of an arbitrary old free side. -/
theorem turn_head (xs g : List Bool) (h : Head) :
    (Spindle.turn ⟨xs,g⟩ h).dst = placed xs.reverse h := by
  induction xs generalizing g h with
  | nil => simp [Spindle.turn,Spindle.pour,placed]
  | cons x xs ih =>
    change (Spindle.turn ⟨xs,x::g⟩ (putBit x h)).dst = _
    rw [ih,placed_one,placed_append,List.reverse_cons]

/-- Push a stop, then run the elementary transfer loop until the
marker head is empty. The number of marks is never read as a Nat. -/
def addTag (s h : Head) : Head × ℕ :=
  let z := Spindle.ForkStep.Turn.transfer s (putBit false h)
  (z.dst,z.work+2)

theorem addTag_eq (n : ℕ) (g xs f : List Bool) :
    addTag ⟨Sequential.Serial.Memory.Frame.marks n,g⟩ ⟨xs,f⟩ = (⟨tag n xs,f.drop (n+1)⟩,5*n+3) := by
  have len : (Sequential.Serial.Memory.Frame.marks n).length = n := by simp [Sequential.Serial.Memory.Frame.marks]
  have cost := (Spindle.turn_eq ⟨Sequential.Serial.Memory.Frame.marks n,g⟩ (putBit false ⟨xs,f⟩)).2.2.1
  simp only [addTag,Spindle.ForkStep.Turn.transfer_eq,cost,turn_head,len]
  rw [placed_one,placed_append,rev_marks,terminated]
  simp only [placed,Spool.tag_tail,tag_length,List.length_nil,add_zero] <;> rfl

def turnSpace (s d : Head) (i : ℕ) :=
  Spindle.ForkStep.size (Spindle.ForkStep.after .copy i (Spindle.ForkStep.Turn.entry s d))

theorem tag_space (n : ℕ) (g xs f : List Bool) (i : ℕ) :
    turnSpace ⟨Sequential.Serial.Memory.Frame.marks n,g⟩ (putBit false ⟨xs,f⟩) i ≤
      n+g.length+(xs.length+max f.length (n+1)) := by
  refine (Spindle.ForkStep.Turn.turn_room ⟨Sequential.Serial.Memory.Frame.marks n,g⟩ (putBit false ⟨xs,f⟩) i).2.2.2.trans ?_
  simp only [Spindle.cells,putBit,Sequential.Serial.Memory.Frame.marks,List.length_replicate,List.length_cons,List.length_tail]
  omega

def tagged (t : ℕ) (xs f : List Bool) : InputTape t × ℕ :=
  let z := addTag ⟨Sequential.Serial.Memory.Frame.marks t,[]⟩ ⟨xs,f⟩
  (⟨z.1,xs,by simp only [z,addTag_eq]⟩,z.2)

theorem tagged_eq (t : ℕ) (xs f : List Bool) :
    tagged t xs f = (prefixed t xs (f.drop (t+1)),5*t+3) := by
  apply Prod.ext
  · apply Subtype.ext
    simp only [tagged,addTag_eq,prefixed]
  · simp only [tagged,addTag_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.turn_head
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.addTag_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.tag_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.Direct.Source.tagged_eq
