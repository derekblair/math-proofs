import URMHandoffState

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Linker Returns Selector
variable {w h n m : ℕ}

/-- The physical stop is present and there is no garbage below it.
In particular no truncated key or operand can be observed. -/
def Form (z : IndexTape.Store w h n m) :=
  ∃ xs : Entries w h n m, z.bits = IndexTape.tape xs []

theorem form_exact (z : IndexTape.Store w h n m) (ok : Form z) :
    z.bits = IndexTape.tape (display z).value.rows [] := by
  obtain ⟨xs,eq⟩ := ok
  simp only [display,eq,IndexTape.drain_tape]

theorem search_form (z : IndexTape.Store w h n m) (ok : Form z)
    (y : Operand w h n m) (key : List Bool) :
    Form (IndexTape.search z.buf y z.bits key [] z.gates z.cost) := by
  obtain ⟨xs,eq⟩ := ok
  refine ⟨(placeBits z.buf key y xs).value.rows,?_⟩
  rw [eq,IndexTape.search_tape] <;> rfl

/-- The job stream need not be valid. An operand instruction leaves
the table alone. Every completed search returns a complete tape. -/
theorem stop_form (i : ℕ) (s t : List Bool) (v : IndexTape.Store w h n m)
    (y : Operand w h n m) (u : ℕ) (le : s.length ≤ i) (ok : Form v) :
    Form (stop s t v y u).1 := by
  induction i generalizing s t v y u with
  | zero =>
    cases s with
    | nil => rw [stop]; exact ok
    | cons b s => simp at le
  | succ i ih =>
    rcases s with _ | ⟨b,s⟩
    · rw [stop]; exact ok
    cases b with
    | false => rw [stop]; exact ok
    | true =>
      rcases s with _ | ⟨a,s⟩
      · rw [stop]; exact ok
      rcases s with _ | ⟨d,s⟩
      · rw [stop]; exact ok
      rw [stop]
      by_cases e : (a || d) = true
      · rw [if_pos e]
        have short := JobTape.opcode_shorter (argWidth w h n m) s a d (u+9)
        exact ih _ _ _ _ _ (Nat.le_of_lt_succ (short.trans_le le)) ok
      · rw [if_neg e]
        apply ih
        · simp only [List.length_cons] at le
          omega
        · exact search_form v ok y _

theorem close_form (buf : Buffer w h n m) (v : Fused.Loaded) :
    Form (closeBank buf v).1 := by
  unfold closeBank
  apply stop_form v.bank.code.bits.length
  · exact le_rfl
  · exact ⟨[],rfl⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.form_exact
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.search_form
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.stop_form
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.close_form
