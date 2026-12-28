import URMOperandWrite

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Selector Sequential
variable {w h n m : ℕ}

structure Restored (w h n m : ℕ) where
  args : List (Operand w h n m)
  pos : Head
  cost : ℕ

/-- Pop a marker before every word. A one causes a fixed-width read.
Only a marker can stop the loop. The first clause is the fallback
on malformed input. The length measure is absent from the machine. -/
def restore (w h n m : ℕ) : List Bool → List Bool → List (Operand w h n m) → ℕ →
    Restored w h n m
  | [], r, a, c => ⟨a,⟨[],r⟩,c⟩
  | false::l, r, a, c => ⟨a,⟨l,false::r⟩,c+3⟩
  | true::l, r, a, c =>
    let z := getWord (argWidth w h n m) l (true::r) [] (c+3)
    let x := (Sequential.fetch (argLayout w h n m) z.bits).value
    restore w h n m z.pos.live z.pos.free (x::a) z.cost
termination_by l _ _ _ => l.length
decreasing_by
  exact Nat.lt_succ_of_le (getWord_shorter (argWidth w h n m) l (true::r) [] (c+3))

theorem decode_arg (x : Operand w h n m) :
    (Sequential.fetch (argLayout w h n m) (record (argLayout w h n m) x)).value = x := by
  simpa only [List.append_nil] using congrArg Readout.value (fetch_record (argLayout w h n m) x [])

/-- Remove exactly the records, with no assumption on the marker or
record below them. Bits of the last row are seen first. -/
theorem restore_body (xs : Entries w h n m) (l r : List Bool)
    (a : List (Operand w h n m)) (c : ℕ) :
    restore w h n m ((body xs).reverse ++ l) r a c =
      restore w h n m l (body xs ++ r) (xs.map Prod.snd ++ a)
        (c+2*(body xs).length+xs.length) := by
  induction xs generalizing l r a c with
  | nil => simp [body]
  | cons x xs ih =>
    simp only [body,List.reverse_append,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append,List.map_cons,List.length_append,List.length_cons]
    rw [ih,restore]
    simp only [get_record,decode_arg]
    simp only [record,List.length_ofFn]
    congr 1 <;> omega

/-- After intervening nested joins the free cells may have any values.
The outer live prefix is restored, even for an empty table. -/
theorem restore_block (xs : Entries w h n m) (l r : List Bool) :
    restore w h n m ((block xs).reverse ++ l) r [] 0 =
      ⟨xs.map Prod.snd,⟨l,block xs ++ r⟩,charge xs⟩ := by
  simp only [block,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
  rw [restore_body,restore]
  simp only [charge,block,List.length_cons,List.append_nil]
  congr 1 <;> omega

theorem pair_price (xs : Entries w h n m) :
    2*charge xs ≤ 2*savePrice xs := by
  rw [charge,savePrice,block_length,saved_length]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.decode_arg
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.restore_body
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.restore_block
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.pair_price
