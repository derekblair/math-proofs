import URMMillCode

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

theorem eval_adder (a b c : Bool) (k : Bool → Bool → Code) (s : State) :
    let z := (cell a b c).value
    execute (adder a b c k) s = bill 5 (execute (k z.1 z.2) s) := by
  simp only [adder,execute,cell,bitOp,bill] <;> congr 1 <;> omega

theorem eval_logic (b h l x z : Bool) (s : State) :
    let c := column b h l x z
    execute (logic b h l x z) s =
      ({s with phase := .row b c.2.1 c.2.2, saved := putBit x s.saved,
        out := putBit c.1 s.out},15) := by
  unfold logic
  rw [eval_adder,execute,eval_adder] <;> rfl

/-- The grouped transition agrees with the command interpreter
on every state, including both short second-input cases. -/
theorem execute_move {s t : State} {p : ℕ} (go : move s = some (p,t)) :
    execute (code s.phase) s = (t,p) := by
  obtain ⟨q,⟨ys,f⟩,⟨bs,g⟩,⟨xs,i⟩,⟨zs,k⟩,⟨us,j⟩,⟨vs,m⟩⟩ := s
  cases q with
  | halt => cases go
  | load => cases ys <;> simp only [move,getBit] at go <;> cases go <;> rfl
  | pick => cases bs <;> simp only [move,getBit] at go <;> cases go <;> rfl
  | clear | seed => cases xs <;> simp only [move,getBit] at go <;> cases go <;> rfl
  | back =>
    cases us <;> cases vs <;>
      simp only [move,getBit,Spindle.popZero] at go <;> cases go <;> rfl
  | row b h l =>
    cases xs with
    | nil => simp only [move,getBit] at go; cases go; rfl
    | cons x xs =>
      cases zs <;> simp only [move,getBit,Spindle.popZero] at go <;> cases go <;>
        simp only [code,execute,readHead,writeHead,getBit,eval_logic,bill] <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.eval_adder
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.eval_logic
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.execute_move
