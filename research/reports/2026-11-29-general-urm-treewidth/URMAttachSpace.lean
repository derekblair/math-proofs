import URMAttachScan
import URMIndexRoot

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Selector
open Sequential (record fetch_record)
variable {b w h n m : ℕ}

/-- At each matched pair the marked word is removed from one
stack and copied onto the other. Fixed input ports are separate. -/
theorem transfer_space (x : Operand w h n m) (s held : List Bool) :
    let p := argLayout w h n m
    let r := Sequential.fetch p (record p x ++ s)
    let z := TableTape.shiftBits (record p r.value) (true::held) 0
    z.1.length + r.rest.length = held.length + (true::(record p x ++ s)).length := by
  simp only [fetch_record,TableTape.shiftBits_eq,List.length_append,List.length_cons,
    List.length_reverse]
  omega

theorem rewind_space (a : Cursor b) (s held : List Bool) :
    (rewind a s held).bits.length = held.length + s.length := by
  simp only [rewind,TableTape.shiftBits_eq,List.length_append,List.length_reverse]

theorem ribbon_le (xs : Entries w h n m) :
    (ribbon xs).length ≤ IndexTape.extent xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨k,y⟩ := x
    simp only [ribbon,List.length_cons,List.length_append,IndexTape.word_length,IndexTape.extent]
    omega

theorem stage_space (data : Script b w n m) (buf : Buffer w h n m) :
    (stage (assemble data buf).value.rows).1.length ≤ JobTape.treeWork data buf := by
  rw [stage_eq]
  exact (ribbon_le _).trans (IndexTape.assembled_extent data buf)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.transfer_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.rewind_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.ribbon_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.stage_space
