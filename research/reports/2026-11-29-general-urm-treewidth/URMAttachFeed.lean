import URMIndexGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Linker KeyBits.Canon
variable {b w h n m : ℕ}

/-- The unused payload stream and the two live job stacks. The
dimensions of a task need not be stored in the cursor. -/
structure Cursor (b : ℕ) where
  pending : List (Payload b)
  bank : JobTape.Bank

def issue (j : Linker.Task w h n m) : Cursor b → Cursor b
  | ⟨[],p⟩ => ⟨[],p⟩
  | ⟨u::us,p⟩ => ⟨us,JobTape.deliver p u j⟩

/-- List specification used only for proofs of composition. -/
def pump : List (Linker.Task w h n m) → Cursor b → Cursor b
  | [], a => a
  | j::js, a => pump js (issue j a)

theorem pump_append (js ks : List (Linker.Task w h n m)) (a : Cursor b) :
    pump (js ++ ks) a = pump ks (pump js a) := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih => exact ih (issue j a)

theorem pump_bank (js : List (Linker.Task w h n m)) (us : List (Payload b))
    (p : JobTape.Bank) :
    (pump js ⟨us,p⟩).bank = JobTape.feed us js p := by
  induction js generalizing us p with
  | nil => cases us <;> rfl
  | cons j js ih =>
    cases us with
    | nil => exact ih [] p
    | cons u us => exact ih us (JobTape.deliver p u j)

def start (us : List (Payload b)) : Cursor b := ⟨us,⟨⟨[false],2⟩,[],0⟩⟩

def finish (s : Buffer w h n m) (a : Cursor b) :=
  let p := a.bank
  IndexTape.run p.code.bits p.keys ⟨s,[false],p.gates,2⟩ (JobTape.blank w h n m) (p.code.work+2)

theorem finish_pump (s : Buffer w h n m) (us : List (Payload b))
    (js : List (Linker.Task w h n m)) :
    finish s (pump js (start us)) = IndexTape.gather s us js [] := by
  simp only [finish,start,pump_bank,IndexTape.gather]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.pump_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.pump_bank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.finish_pump
