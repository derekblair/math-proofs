import URMStreamReturnTape
import URMStreamSavedCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open Returns Linker Selector Sequential
/-- The unoccupied part of the tape after overwriting a sequence.
Its old contents are never inspected. -/
def vacate : List Bool → List Bool → List Bool
  | [], r => r
  | _::xs, r => vacate xs r.tail

theorem vacate_append (xs ys r : List Bool) :
    vacate (xs ++ ys) r = vacate ys (vacate xs r) := by
  induction xs generalizing r <;> simp_all only [vacate,List.nil_append,List.cons_append]

theorem vacate_length (xs r : List Bool) :
    (vacate xs r).length = r.length - xs.length := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    rw [vacate,ih,List.length_tail,List.length_cons]
    omega

/-- A fixed-width field delivered in forward bit order. Each write
is followed by a right step. No branch tests the data. -/
def putWord : List Bool → Head → ℕ → Head × ℕ
  | [], p, c => (p,c)
  | x::xs, p, c => putWord xs (putBit x p) (c+2)

theorem putWord_eq (xs l r : List Bool) (c : ℕ) :
    putWord xs ⟨l,r⟩ c = (⟨xs.reverse ++ l,vacate xs r⟩,c+2*xs.length) := by
  induction xs generalizing l r c with
  | nil => simp [putWord,vacate]
  | cons x xs ih =>
    simp only [putWord,putBit,ih,vacate,List.reverse_cons,List.append_assoc,
      List.cons_append,List.nil_append,List.length_cons]
    congr 1 <;> omega

structure Field where
  bits : List Bool
  pos : Head
  cost : ℕ

/-- A left step precedes each read. Prepending to the field register
undoes the reversal. The short-input fallback is unreachable on a
complete record. -/
def getWord : ℕ → List Bool → List Bool → List Bool → ℕ → Field
  | 0, l, r, a, c => ⟨a,⟨l,r⟩,c⟩
  | _+1, [], r, a, c => ⟨a,⟨[],r⟩,c⟩
  | d+1, x::l, r, a, c => getWord d l (x::r) (x::a) (c+2)

theorem getWord_shorter (d : ℕ) (l r a : List Bool) (c : ℕ) :
    (getWord d l r a c).pos.live.length ≤ l.length := by
  induction d generalizing l r a c with
  | zero => exact le_rfl
  | succ d ih =>
    cases l with
    | nil => exact le_rfl
    | cons x l => exact (ih l (x::r) (x::a) (c+2)).trans (Nat.le_succ _)

theorem getWord_eq (xs l r a : List Bool) (c : ℕ) :
    getWord xs.length (xs ++ l) r a c =
      ⟨xs.reverse ++ a,⟨l,xs.reverse ++ r⟩,c+2*xs.length⟩ := by
  induction xs generalizing r a c with
  | nil => simp [getWord]
  | cons x xs ih =>
    simp only [List.length_cons,List.cons_append,getWord,ih,List.reverse_cons,
      List.append_assoc,List.nil_append]
    congr 1 <;> omega

theorem get_record {w h n m : ℕ} (x : Operand w h n m) (l r : List Bool) (c : ℕ) :
    let bits := record (argLayout w h n m) x
    getWord (argWidth w h n m) (bits.reverse ++ l) r [] c =
      ⟨bits,⟨l,bits ++ r⟩,c+2*argWidth w h n m⟩ := by
  simpa only [record,List.length_reverse,List.length_ofFn,List.reverse_reverse,
    List.append_nil] using getWord_eq (record (argLayout w h n m) x).reverse l r [] c

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.vacate_append
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.vacate_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.putWord_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.getWord_shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.getWord_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.get_record
