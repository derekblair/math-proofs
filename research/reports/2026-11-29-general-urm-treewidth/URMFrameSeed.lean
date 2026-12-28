import URMFrameTransfer
import URMWidthHalf

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open KeyBits

/-- The seven pushes on each of two stacks are fixed instructions.
The slot count is read only as a unary tape. -/
def seven (xs : List Bool) := true::true::true::true::true::true::true::xs

theorem seven_marks (i : ℕ) : seven (marks i) = marks (i+7) := by
  unfold seven
  simp only [← marks_succ]

theorem seven_tag (i : ℕ) : seven (tag i []) = tag (i+7) [] := rfl

structure Seed where
  slots : List Bool
  word : List Bool
  fuel : List Bool
  cost : ℕ

/-- Reserve a mark of fuel per seed one. One scan consumes the
argument and leaves a second slot tape for constructing the clock. -/
def seed : List Bool → Seed → Seed
  | [], s => { s with cost := s.cost+1 }
  | _::bs, s => seed bs ⟨true::s.slots,seven s.word,seven s.fuel,s.cost+33⟩

theorem seed_eq (b j n p : ℕ) :
    seed (marks b) ⟨marks j,tag n [],marks n,p⟩ =
      ⟨marks (j+b),tag (n+7*b) [],marks (n+7*b),p+33*b+1⟩ := by
  induction b generalizing j n p with
  | zero => simp [marks,seed]
  | succ b ih =>
    rw [marks_succ,seed,seven_tag,seven_marks,← marks_succ j,ih]
    rw [show j+1+b = j+b.succ by omega,show n+7+7*b = n+7*b.succ by omega,
      show p+33+33*b+1 = p+33*b.succ+1 by omega]

def prepare (bs : List Bool) := seed bs ⟨[],[true,false],[true],6⟩

theorem prepare_eq (b : ℕ) :
    prepare (marks b) = ⟨marks b,tag (7*b+1) [],marks (7*b+1),33*b+7⟩ := by
  have h := seed_eq b 0 1 6
  rw [zero_add,add_comm 1 (7*b),show 6+33*b+1 = 33*b+7 by omega] at h
  exact h

def discard : List Bool → ℕ → ℕ
  | [], p => p+1
  | _::xs, p => discard xs (p+3)

theorem discard_eq (n p : ℕ) : discard (marks n) p = p+3*n+1 := by
  induction n generalizing p with
  | zero => simp [marks,discard]
  | succ n ih => rw [marks_succ,discard,ih]; omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.seven_marks
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.seven_tag
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.seed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.prepare_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.discard_eq
