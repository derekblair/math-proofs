import URMOperandWord

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Selector Sequential
variable {w h n m : ℕ}

/-- Specification in physical order. A zero starts the block, then
each operand ends with a one. The keys stay at the linker. -/
def body : Entries w h n m → List Bool
  | [] => []
  | x::xs => record (argLayout w h n m) x.2 ++ true::body xs

def block (xs : Entries w h n m) := false::body xs

theorem block_length (xs : Entries w h n m) :
    (block xs).length = xs.length+1 + xs.length*argWidth w h n m := by
  unfold block
  induction xs with
  | nil => simp [body]
  | cons x xs ih =>
    simp only [body,List.length_cons,List.length_append,record,List.length_ofFn,
      Nat.succ_mul] at ih ⊢
    omega

/-- The input interface supplies an entry or the end of the stream.
Charge one test at each request, including the final one. -/
def storeRows : Entries w h n m → Head → ℕ → Head × ℕ
  | [], p, c => (p,c+1)
  | x::xs, p, c =>
    let z := putWord (record (argLayout w h n m) x.2) p (c+1)
    storeRows xs (putBit true z.1) (z.2+2)

def storeBlock (xs : Entries w h n m) (p : Head) := storeRows xs (putBit false p) 2

def charge (xs : Entries w h n m) := 2*(block xs).length + (xs.length+1)

theorem storeRows_eq (xs : Entries w h n m) (l r : List Bool) (c : ℕ) :
    storeRows xs ⟨l,r⟩ c =
      (⟨(body xs).reverse ++ l,vacate (body xs) r⟩,
        c+2*(body xs).length+(xs.length+1)) := by
  induction xs generalizing l r c with
  | nil => simp [storeRows,body,vacate]
  | cons x xs ih =>
    simp only [storeRows,putWord_eq,putBit,ih,body,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.cons_append,List.nil_append,vacate_append,vacate,
      List.length_append,List.length_cons]
    congr 1 <;> omega

theorem storeBlock_eq (xs : Entries w h n m) (l r : List Bool) :
    storeBlock xs ⟨l,r⟩ = (⟨(block xs).reverse ++ l,vacate (block xs) r⟩,charge xs) := by
  simp only [storeBlock,putBit,storeRows_eq,charge,block,vacate,List.reverse_cons,
    List.append_assoc,List.cons_append,List.nil_append,List.length_cons]
  congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.block_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.storeRows_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.storeBlock_eq
