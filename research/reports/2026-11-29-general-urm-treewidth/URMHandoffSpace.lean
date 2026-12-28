import URMHandoffRestore
import URMAttachSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector OperandTape
variable {w h n m : ℕ}

theorem packed_length (xs : List (Operand w h n m)) :
    (packed xs).length = xs.length*(1+argWidth w h n m) := by
  induction xs with
  | nil => simp [packed]
  | cons x xs ih =>
    rw [packed,List.length_cons,List.length_append,IndexTape.word_length,ih,
      List.length_cons,Nat.succ_mul]
    omega

/-- Each recovered word takes the space of its previous word and
marker. The waiting block had a further one-bit stop. -/
theorem recover_block (xs : Entries w h n m) (l r : List Bool) :
    let z := recover w h n m ((OperandTape.block xs).reverse ++ l) r [] 0
    z.bits = packed (xs.map Prod.snd) ∧ z.pos = ⟨l,OperandTape.block xs ++ r⟩ ∧
      z.cost = OperandTape.charge xs ∧ z.bits.length+1 = (OperandTape.block xs).length := by
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [recover_empty,restore_block,flatten,packed_length,List.length_map,
      OperandTape.block_length,
      mul_add,mul_one] <;> omega

theorem stack_le (xs : Entries w h n m) :
    (packed (xs.map Prod.snd)).length ≤ IndexTape.extent xs := by
  rw [packed_length,List.length_map,← Attach.ribbon_length xs]
  exact Attach.ribbon_le xs

/-- At a completed join the two operand stacks fit above the
two former stops. This excludes fixed ports and the job bank. -/
theorem join_space (xs ys : Entries w h n m) :
    (packed (xs.map Prod.snd)).length + (Attach.stage ys).1.length ≤
      IndexTape.extent xs + IndexTape.extent ys := by
  rw [Attach.stage_eq]
  exact Nat.add_le_add (stack_le xs) (Attach.ribbon_le ys)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.packed_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.recover_block
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.stack_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.join_space
