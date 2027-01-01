import URMIndexGather

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Selector KeyBits.Canon
variable {b w h n m : ℕ}

/-- Number of table bits above the stop. -/
def extent : Entries w h n m → ℕ
  | [] => 0
  | (k,_)::xs => 2*k.length+2+argWidth w h n m + extent xs

theorem tape_length (xs : Entries w h n m) (tail : List Bool) :
    (tape xs tail).length = extent xs + 1 + tail.length := by
  induction xs with
  | nil => simp [tape,extent,add_comm]
  | cons z xs ih =>
    obtain ⟨k,y⟩ := z
    rw [tape_cons,List.length_append,row_length,ih,extent]
    omega

/-- At a completed probe before the test, the marked portion of
the row has moved to scratch and the operand is still unread. -/
theorem probe_space (k rest key held : List Bool) :
    let v := probe (Spool.cells k (false::rest)) key held
    v.held.length + v.rest.length =
      held.length + (true::Spool.cells k (false::rest)).length := by
  have eq : true::Spool.cells k (false::rest) = label k ++ rest := by
    rw [label,List.cons_append,cells_tail]
  simp only [probe_eq,eq,List.length_append,List.length_reverse]
  omega

theorem place_extent (s : Buffer w h n m) (x : Operand w h n m) (key : List Bool)
    (xs : Entries w h n m) :
    extent (placeBits s key x xs).value.rows ≤
      2*key.length+2+argWidth w h n m + extent xs := by
  induction xs with
  | nil => exact le_rfl
  | cons z xs ih =>
    obtain ⟨k,y⟩ := z
    by_cases eq : (compareBits key k).value = true
    · simp only [placeBits,if_pos eq,extent]
      omega
    · simp only [placeBits,if_neg eq,extent]
      omega

theorem words_pos (j : Linker.Task w h n m) : 1 ≤ JobTape.words j := by
  cases j <;> simp only [JobTape.words] <;> omega

theorem pair_room (u : Payload b) (j : Linker.Task w h n m) :
    22+11*(render u).value.length+(17+4*argWidth w h n m) ≤ JobTape.pairWork u j := by
  have hmul := Nat.mul_le_mul_right (JobTape.unit w h n m) (words_pos j)
  rw [one_mul] at hmul
  exact Nat.add_le_add_left hmul _

/-- Holds for any paired suffix and any initial register clock. -/
theorem node_extent (s : Buffer w h n m) (us : List (Payload b))
    (js : List (Linker.Task w h n m)) :
    extent (Linker.node s us js).value.rows ≤ JobTape.work us js := by
  induction us generalizing js with
  | nil => cases js <;> exact le_rfl
  | cons u us ih =>
    cases js with
    | nil => exact le_rfl
    | cons j js =>
      let z := Linker.node s us js
      let a := perform z.value.buf j
      change extent (placeBits a.1 (render u).value a.2 z.value.rows).value.rows ≤
        JobTape.pairWork u j + JobTape.work us js
      apply (place_extent _ _ _ _).trans
      exact Nat.add_le_add (by have h := pair_room u j; omega) (ih js)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.tape_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.probe_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.place_extent
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.words_pos
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.pair_room
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.node_extent
