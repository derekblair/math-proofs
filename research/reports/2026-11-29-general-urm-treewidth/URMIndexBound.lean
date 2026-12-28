import URMIndexExtent

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker KeyBits.Canon
open JobTape (work pairWork)
variable {b w h n m : ℕ}

theorem price_le (key : List Bool) (xs : Entries w h n m) :
    price key xs ≤ 15*extent xs + miss (argWidth w h n m) key.length := by
  induction xs with
  | nil => simp [extent,price]
  | cons z xs ih =>
    obtain ⟨k,y⟩ := z
    have common := min_le_right key.length k.length
    by_cases eq : (compareBits key k).value = true
    · simp only [price,if_pos eq,visitCost,extent,miss]
      omega
    · simp only [price,if_neg eq,visitCost,extent]
      omega

theorem drain_le (xs : Entries w h n m) :
    drainCost xs ≤ 6*extent xs + 3 := by
  induction xs with
  | nil => exact le_rfl
  | cons z xs ih =>
    obtain ⟨k,y⟩ := z
    rw [drainCost,extent]
    omega

/-- Amortize the scan over the job work. Each pair contributes at
least one unit and supplies its own key and at least one word. -/
theorem square_step {a p z : ℕ} (hp : 1 ≤ p) (hz : z ≤ 15*(p+a)) :
    15*a^2 + z ≤ 15*(p+a)^2 := by
  have room := Nat.mul_le_mul_right (p+a) hp
  rw [one_mul] at room
  calc
    _ ≤ 15*a^2 + 15*(p*(p+a)) := Nat.add_le_add_left (hz.trans (Nat.mul_le_mul_left _ room)) _
    _ ≤ 15*(p+a)^2 := by nlinarith [Nat.zero_le (p*a)]

theorem prices_le (s : Buffer w h n m) (us : List (Payload b))
    (js : List (Linker.Task w h n m)) : prices s us js ≤ 15*(work us js)^2 := by
  induction us generalizing js with
  | nil => cases js <;> exact Nat.zero_le _
  | cons u us ih =>
    cases js with
    | nil => exact Nat.zero_le _
    | cons j js =>
      have room := pair_room u j
      have old := node_extent s us js
      have localCost := price_le (render u).value (Linker.node s us js).value.rows
      unfold miss at localCost
      rw [prices,work]
      apply (Nat.add_le_add_right (ih js) _).trans
      apply square_step <;> omega

theorem cost_le (s : Buffer w h n m) (us : List (Payload b))
    (js : List (Linker.Task w h n m)) : cost s us js ≤ 15*(JobTape.gather s us js).work^2 := by
  have d := drain_le (Linker.node s us js).value.rows
  have e := node_extent s us js
  have p := prices_le s us js
  simp only [cost,JobTape.gather_eq,add_sq]
  omega

theorem gather_le (s : Buffer w h n m) (us : List (Payload b))
    (js : List (Linker.Task w h n m)) (tail : List Bool) :
    (gather s us js tail).cost ≤ 15*(gather s us js tail).jobs.work^2 := by
  rw [gather_eq]
  exact cost_le s us js

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.price_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.drain_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.square_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.prices_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.cost_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.gather_le
