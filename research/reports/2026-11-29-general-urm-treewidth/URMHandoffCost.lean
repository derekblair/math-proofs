import URMHandoffSpace
import URMHandoffJoin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector
variable {w h n m : ℕ}

/-- The entire table may be requested. Each operand bit gets a
write and an advance, including in the final root probe. -/
def portCost (xs : Entries w h n m) := xs.length * (2*argWidth w h n m)

/-- Per restored operand, read the fixed scratch word into ports
(4W), emit a word and marker (2W+2), then pop the marker (3).
The outer pass already pays for reading the operand itself. -/
def repackCost (xs : Entries w h n m) := xs.length * (6*argWidth w h n m+5)

theorem repack_le (xs : Entries w h n m) :
    repackCost xs ≤ 4*OperandTape.charge xs := by
  rw [repackCost,OperandTape.charge,OperandTape.block_length]
  simp only [mul_add,mul_left_comm xs.length 6,mul_comm xs.length 5]
  omega

theorem room (xs : Entries w h n m) :
    portCost xs ≤ 2*IndexTape.extent xs ∧ repackCost xs ≤ 6*IndexTape.extent xs := by
  have h := stack_le xs
  rw [packed_length,List.length_map,mul_add,mul_one] at h
  simp only [portCost,repackCost,mul_add,mul_left_comm xs.length 6,mul_left_comm xs.length 2,
    mul_comm xs.length 5]
  constructor <;> omega

/-- Count the actual left and right group visits, even when
their seed lists are empty. No replay charge if the left is empty. -/
def repeats (W : ℕ) : List (List (List (Seed w n m))) → ℕ
  | [] => 0
  | g::gs => 2*W + g.length*(2*W) + repeats W gs

theorem pass_le (ys : Entries w h n m) (gs : List (List (Seed w n m)))
    (len : ys.length = gs.length) :
    gs.length * (2*argWidth w h n m) ≤ Attach.passCost ys gs := by
  induction ys generalizing gs with
  | nil => rw [← len,List.length_nil,zero_mul]; exact Nat.zero_le _
  | cons y ys ih =>
    cases gs with
    | nil => exact Nat.zero_le _
    | cons g gs =>
      have le := ih gs (Nat.succ.inj len)
      rw [List.length_cons,Nat.succ_mul,Attach.passCost]
      omega

theorem repeats_le (xs : List (Operand w h n m)) (ys : Entries w h n m)
    (gs : List (List (List (Seed w n m)))) (len : xs.length = gs.length)
    (each : ∀ g ∈ gs, ys.length = g.length) :
    repeats (argWidth w h n m) gs ≤ Attach.outerCost ys xs gs := by
  induction gs generalizing xs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have pass := pass_le ys g (each g (by simp))
      have rest := ih xs (Nat.succ.inj len) (fun v hv => each v (List.mem_cons_of_mem _ hv))
      rw [repeats,Attach.outerCost]
      omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.repack_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.pass_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.repeats_le
