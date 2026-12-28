import URMJobArity
import URMSpoolExtent

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open Returns Linker KeyBits.Canon
variable {b w h n m : ℕ}

/-- Combined live cells just before reading. Both stacks grow
monotonically during delivery. The plain insertion buffer is separate. -/
def size (p : Bank) := p.code.bits.length + p.keys.length

def pairCells (u : Payload b) (j : Linker.Task w h n m) :=
  4 + 2*(render u).value.length + words j * (3+argWidth w h n m)

theorem size_deliver (p : Bank) (u : Payload b) (j : Linker.Task w h n m) :
    size (deliver p u j) = size p + pairCells u j := by
  simp only [size,deliver,TableTape.Tags.normalized_eq,Spool.put_eq,pushTask_size,
    place,Spool.cells_length,List.length_reverse,List.length_cons,pairCells]
  omega

theorem space_price (u : Payload b) (j : Linker.Task w h n m) :
    4*pairCells u j ≤ pairWork u j := by
  have hmul := Nat.mul_le_mul_left (words j)
    (show 4*(3+argWidth w h n m) ≤ unit w h n m by unfold unit; omega)
  rw [← mul_assoc,mul_comm (words j) 4,mul_assoc] at hmul
  unfold pairCells pairWork
  omega

theorem size_feed (us : List (Payload b)) (js : List (Linker.Task w h n m)) (p : Bank) :
    4*size (feed us js p) ≤ 4*size p + work us js := by
  induction us generalizing js p with
  | nil => cases js <;> simp [feed,work]
  | cons u us ih =>
    cases js with
    | nil => simp [feed,work]
    | cons j js =>
      have a := ih js (deliver p u j)
      rw [size_deliver] at a
      have z := space_price u j
      rw [feed,work]
      omega

theorem gather_space (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m)) :
    4*size (feed us js ⟨⟨[false],2⟩,[],0⟩) ≤ (gather s us js).work := by
  rw [gather_eq]
  apply (size_feed us js _).trans
  change 4*1+work us js ≤ work us js + 7
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.size_deliver
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.space_price
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.size_feed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.gather_space
