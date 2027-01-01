import URMHandoffPop

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker Selector OperandTape
variable {w h n m : ℕ}

abbrev Closed (w h n m : ℕ) := IndexTape.Store w h n m × ℕ

/-- Halt with the table still on its insertion stack. No emitted
list and no new stack at the transition from writing to reading. -/
def stop : List Bool → List Bool → IndexTape.Store w h n m → Operand w h n m → ℕ →
    Closed w h n m
  | false::_, _, z, _, c => (z,c+3)
  | true::a::d::ops, keys, z, y, c =>
    if a || d then
      let f := getWord (argWidth w h n m) ops [] [] (c+9)
      let x := (Sequential.fetch (argLayout w h n m) f.bits).value
      let u := JobTape.executeArg a d z.buf x y
      stop f.pos.live keys (IndexTape.update z u.1) u.2 f.cost
    else
      let k := Spool.turn false keys [] (c+9)
      let t := IndexTape.search z.buf y z.bits k.out [] z.gates z.cost
      stop ops k.rest t (JobTape.blank w h n m) k.cost
  | _, _, z, _, c => (z,c)
termination_by ops _ _ _ _ => ops.length
decreasing_by
  all_goals
    first
    | exact JobTape.opcode_shorter _ _ _ _ _
    | simp only [List.length_cons] <;> omega

def observe (r : Closed w h n m) := IndexTape.release r.1 r.2

theorem stop_eq (ops keys : List Bool) (z : IndexTape.Store w h n m)
    (x : Operand w h n m) (c : ℕ) :
    observe (stop ops keys z x c) = IndexTape.run ops keys z x c := by
  suffices ∀ i : ℕ, ∀ (s t : List Bool) (v : IndexTape.Store w h n m)
      (y : Operand w h n m) (u : ℕ), s.length ≤ i →
      observe (stop s t v y u) = IndexTape.run s t v y u from
    this ops.length ops keys z x c le_rfl
  intro i
  induction i with
  | zero =>
    intro s t v y u le
    cases s with
    | nil => rw [stop,IndexTape.run] <;> rfl
    | cons b s => simp at le
  | succ i ih =>
    intro s t v y u le
    rcases s with _ | ⟨b,s⟩
    · rw [stop,IndexTape.run] <;> rfl
    cases b with
    | false => rw [stop,IndexTape.run] <;> rfl
    | true =>
      rcases s with _ | ⟨a,s⟩
      · rw [stop,IndexTape.run] <;> rfl
      rcases s with _ | ⟨d,s⟩
      · rw [stop,IndexTape.run] <;> rfl
      rw [stop,IndexTape.run]
      by_cases e : (a || d) = true
      · rw [if_pos e,if_pos e]
        apply ih
        exact Nat.le_of_lt_succ ((JobTape.opcode_shorter (argWidth w h n m) s a d (u+9)).trans_le le)
      · rw [if_neg e,if_neg e]
        apply ih
        simp only [List.length_cons] at le
        omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.stop_eq
