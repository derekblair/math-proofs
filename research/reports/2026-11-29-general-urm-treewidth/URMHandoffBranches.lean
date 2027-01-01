import URMHandoffFold
import URMAttachStage

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector OperandTape
variable {w h n m : ℕ}

/-- The waiting left block is written before descending right. -/
def saveArg (v : Head × ℕ) (_ : List Bool) (x : Operand w h n m) : Bool × Head × ℕ :=
  let z := putWord (Sequential.record (argLayout w h n m) x) v.1 (v.2+1)
  (false,putBit true z.1,z.2+2)

def endRows {α : Type} (z : α × ℕ) := (z.1,z.2+1)

theorem save_rows (xs : Entries w h n m) (p : Head) (c : ℕ) :
    endRows (inspectRows saveArg xs (p,c)) = storeRows xs p c := by
  induction xs generalizing p c with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨k,x⟩ := z
    simp only [inspectRows,saveArg,Bool.false_eq_true,if_false,storeRows,ih]

def save (w h n m : ℕ) (s : List Bool) (p : Head) :=
  endRows (visit (saveArg (w := w) (h := h) (n := n) (m := m)) s (putBit false p,2))

theorem save_eq (w h n m : ℕ) (s : List Bool) (p : Head) :
    save w h n m s p = storeBlock (IndexTape.drain w h n m s).rows p := by
  rw [save,visit_eq,save_rows,storeBlock]

/-- The right child is traversed once to prepare the replay stack. -/
def stageArg (v : List Bool × ℕ) (_ : List Bool) (x : Operand w h n m) :
    Bool × List Bool × ℕ :=
  let z := TableTape.shiftBits (Sequential.record (argLayout w h n m) x) (true::v.1) 0
  (false,z.1,v.2+3+2*z.2)

theorem stage_rows (xs : Entries w h n m) (s : List Bool) (c : ℕ) :
    endRows (inspectRows stageArg xs (s,c)) = Attach.bufferRows xs s c := by
  induction xs generalizing s c with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨k,x⟩ := z
    simp only [inspectRows,stageArg,Bool.false_eq_true,if_false,Attach.bufferRows,ih]

def stage (w h n m : ℕ) (s : List Bool) :=
  let z := endRows (visit (stageArg (w := w) (h := h) (n := n) (m := m)) s ([],0))
  let r := TableTape.shiftBits z.1 [] 0
  (r.1,z.2+5*r.2+1)

theorem stage_eq (w h n m : ℕ) (s : List Bool) :
    stage w h n m s = Attach.stage (IndexTape.drain w h n m s).rows := by
  simp only [stage,visit_eq,stage_rows,Attach.stage]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.save_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.save_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.stage_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.stage_eq
