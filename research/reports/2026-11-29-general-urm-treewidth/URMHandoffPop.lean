import URMIndexBound

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector Sequential
variable {w h n m : ℕ}

/-- The leading one has already been removed. Only the current
key and one fixed word are live above the unread suffix. -/
structure Item (w h n m : ℕ) where
  key : List Bool
  arg : Operand w h n m
  rest : List Bool
  toll : ℕ

def pop (w h n m : ℕ) (xs : List Bool) : Item w h n m :=
  let k := Spool.turn false xs [] 3
  let q := TableTape.shiftBits k.out [] 0
  let a := Sequential.fetch (argLayout w h n m) k.rest
  ⟨q.1,a.value,a.rest,k.cost+5*q.2+1+2*a.reads⟩

theorem shorter (w h n m : ℕ) (xs : List Bool) :
    (pop w h n m xs).rest.length < (true::xs).length :=
  Nat.lt_succ_of_le ((IndexTape.fetch_le w h n m _).trans
    (IndexTape.plain_rest xs.length xs [] 3 le_rfl))

theorem pop_eq (k : List Bool) (x : Operand w h n m) (s : List Bool) :
    pop w h n m (Spool.cells k (false::(record (argLayout w h n m) x ++ s))) =
      ⟨k,x,s,12*k.length+7+2*argWidth w h n m⟩ := by
  simp only [pop,Spool.turn_plain,TableTape.shiftBits_eq,List.append_nil,
    List.reverse_reverse,List.length_reverse,fetch_record]
  congr 1 <;> omega

/-- Reference observation. A consumer can stop after any one pop. -/
theorem drain_cons (w h n m : ℕ) (xs : List Bool) :
    IndexTape.drain w h n m (true::xs) =
      let p := pop w h n m xs
      let z := IndexTape.drain w h n m p.rest
      ⟨(p.key,p.arg)::z.rows,z.rest,p.toll+z.cost⟩ := by
  rw [IndexTape.drain] <;> rfl

theorem pull_count (k : ℕ) (s : List Bool) : (Sequential.pull k s).reads = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [Sequential.pull,ih]

theorem ports_le (w h n m : ℕ) (xs : List Bool) :
    2*argWidth w h n m ≤ (pop w h n m xs).toll := by
  simp only [pop,Sequential.fetch,pull_count]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.shorter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.pop_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.drain_cons
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.pull_count
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.ports_le
