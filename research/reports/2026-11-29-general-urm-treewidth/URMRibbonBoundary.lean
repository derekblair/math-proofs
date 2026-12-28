import URMRibbonSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks marks_succ)

theorem split_loop (n m j l : ℕ) (u : Machine) :
    runBlocks n m (marks (j+l)) u =
      runBlocks n m (marks l) (runBlocks n m (marks j) u) := by
  induction j generalizing u with
  | zero => rw [zero_add] <;> rfl
  | succ j ih =>
    rw [Nat.succ_add,marks_succ (j+l),marks_succ j]
    simp only [runBlocks,ih]

theorem resume (n m j l : ℕ) (t b : List Bool) :
    startBlocks n m (kit n m (j+l)) t b =
      runBlocks n m (marks l) (startBlocks n m (kit n m j) t b) := by
  simp only [startBlocks,kit,split_loop n m j l]

/-- Count the actual data lists at a block boundary. The parked
bank clock belongs to the enclosing decision supply. -/
def space (future bankClock : List Bool) (u : Machine) :=
  let z := u.stage
  z.saved.length+z.pass.rest.length+z.pass.stack.length+z.bank.length+
    u.ctrl.socket.length+u.ctrl.row.cell.length+u.ctrl.row.edges.length+
    u.ctrl.row.past.length+future.length+bankClock.length

theorem file_size (n m j : ℕ) (t b : List Bool) :
    let u := Serial.execute n m j t b
    u.saved.length+u.pass.rest.length = t.length ∧
      u.pass.stack.length = j*cellBits n m ∧ u.bank = b := by
  have h := congrArg List.length (HeadTape.execute_space n m j t b).1
  simp only [HeadTape.contents,List.length_append,List.length_reverse] at h
  obtain ⟨pass,bank,_⟩ := HeadTape.execute_spec n m j t b
  intro u
  unfold u
  rw [Serial.execute_eq]
  refine ⟨h,?_,bank⟩
  simp only [addFee,pass,(HeadTape.stack_extent n m j t b).1]

theorem boundary_size (n m j l : ℕ) (t b : List Bool) :
    space (marks l) (marks (bankSize n m)) (startBlocks n m (kit n m j) t b) =
      t.length+j*cellBits n m+b.length+(2+(n+1))+cellBits n m+m+j+l+bankSize n m := by
  obtain ⟨a,c,e⟩ := file_size n m j t b
  simp only [space,start_eq,control,timers,Extent.marks_length,a,c,e]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.split_loop
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.resume
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.file_size
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.boundary_size
