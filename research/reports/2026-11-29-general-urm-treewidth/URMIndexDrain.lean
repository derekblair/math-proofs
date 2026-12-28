import URMIndexFormat

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Selector Sequential
variable {w h n m : ℕ}

structure Released (w h n m : ℕ) where
  rows : Entries w h n m
  rest : List Bool
  cost : ℕ

/-- Even a truncated marked key leaves no more bits than it received. -/
theorem plain_rest (d : ℕ) (s t : List Bool) (c : ℕ) (le : s.length ≤ d) :
    (Spool.turn false s t c).rest.length ≤ d := by
  induction d generalizing s t c with
  | zero =>
    cases s with
    | nil => exact le_rfl
    | cons x xs => simp at le
  | succ d ih =>
    cases s with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      cases x with
      | false => exact (Nat.le_succ xs.length).trans le
      | true =>
        cases xs with
        | nil => exact Nat.zero_le _
        | cons y ys =>
          have small : ys.length ≤ d := by
            simp only [List.length_cons] at le
            omega
          exact (ih ys (y::t) (c+7) small).trans (Nat.le_succ d)

/-- Read the completed table once. Turn the marked key into a
temporary, then shift it back into plain output order. A fixed
operand goes directly to the receiving ports. Constructing the
list of delivered entries is outside this transfer charge. -/
def drain (w h n m : ℕ) : List Bool → Released w h n m
  | [] => ⟨[],[],0⟩
  | false::tail => ⟨[],tail,3⟩
  | true::xs =>
    let k := Spool.turn false xs [] 3
    let q := TableTape.shiftBits k.out [] 0
    let a := Sequential.fetch (argLayout w h n m) k.rest
    let z := drain w h n m a.rest
    ⟨(q.1,a.value)::z.rows,z.rest,k.cost+5*q.2+1+2*a.reads+z.cost⟩
termination_by s => s.length
decreasing_by
  exact Nat.lt_succ_of_le ((fetch_le w h n m _).trans (plain_rest xs.length xs [] 3 le_rfl))

def drainCost : Entries w h n m → ℕ
  | [] => 3
  | (k,_)::xs => 12*k.length+7+2*argWidth w h n m + drainCost xs

theorem drain_tape (xs : Entries w h n m) (tail : List Bool) :
    drain w h n m (tape xs tail) = ⟨xs,tail,drainCost xs⟩ := by
  induction xs with
  | nil => rw [tape,drain,drainCost]
  | cons x xs ih =>
    obtain ⟨k,y⟩ := x
    simp only [tape,drain,Spool.turn_plain,TableTape.shiftBits_eq,List.append_nil,
      List.reverse_reverse,List.length_reverse,fetch_record,ih,drainCost]
    congr 1 <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.plain_rest
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.drain_tape
