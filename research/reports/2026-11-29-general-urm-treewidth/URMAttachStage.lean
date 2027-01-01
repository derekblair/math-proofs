import URMAttachSeeds
import URMIndexExtent

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Selector Sequential
variable {w h n m : ℕ}

/-- Pop order on a dedicated right operand stack. The leading
cell permits a stack test even for a zero-width data field. -/
def ribbon : Entries w h n m → List Bool
  | [] => []
  | x::xs => true::(record (argLayout w h n m) x.2 ++ ribbon xs)

theorem ribbon_length (xs : Entries w h n m) :
    (ribbon xs).length = xs.length*(1+argWidth w h n m) := by
  induction xs with
  | nil => simp [ribbon]
  | cons x xs ih =>
    rw [ribbon,List.length_cons,List.length_append,IndexTape.word_length,ih,
      List.length_cons,Nat.succ_mul]
    omega

/-- Write each operand in the order of delivery. The fixed field
loop has no branch on its bits. -/
def bufferRows : Entries w h n m → List Bool → ℕ → List Bool × ℕ
  | [], held, c => (held,c+1)
  | x::xs, held, c =>
    let z := TableTape.shiftBits (record (argLayout w h n m) x.2) (true::held) 0
    bufferRows xs z.1 (c+3+2*z.2)

theorem bufferRows_eq (xs : Entries w h n m) (held : List Bool) (c : ℕ) :
    bufferRows xs held c =
      ((ribbon xs).reverse ++ held,c+2*(ribbon xs).length+xs.length+1) := by
  induction xs generalizing held c with
  | nil => simp [bufferRows,ribbon]
  | cons x xs ih =>
    simp only [bufferRows,ih,TableTape.shiftBits_eq,ribbon,List.reverse_cons,
      List.reverse_append,List.append_assoc,List.cons_append,List.nil_append,
      List.length_cons,List.length_append]
    congr 1 <;> omega

def stage (xs : Entries w h n m) :=
  let z := bufferRows xs [] 0
  let r := TableTape.shiftBits z.1 [] 0
  (r.1,z.2+5*r.2+1)

def stageCost (xs : Entries w h n m) := 7*(ribbon xs).length+xs.length+2

theorem stage_eq (xs : Entries w h n m) :
    stage xs = (ribbon xs,stageCost xs) := by
  simp only [stage,bufferRows_eq,TableTape.shiftBits_eq,List.append_nil,
    List.reverse_reverse,List.length_reverse,stageCost]
  congr 1 <;> omega

theorem stage_le (xs : Entries w h n m) : stageCost xs ≤ 8*IndexTape.extent xs+2 := by
  unfold stageCost
  induction xs with
  | nil => simp [ribbon,IndexTape.extent]
  | cons x xs ih =>
    obtain ⟨k,y⟩ := x
    simp only [ribbon,List.length_cons,List.length_append,IndexTape.word_length,
      IndexTape.extent]
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.ribbon_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.bufferRows_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.stage_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.stage_le
