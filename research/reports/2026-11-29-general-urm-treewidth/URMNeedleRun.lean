import URMNeedle

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle
open Forest.Stream.Returns (Head putBit getBit)

/-- Expand one synchronous transition. An exhausted source skips
the push to saved, with the earlier padding charge of eight. -/
theorem cycle (s : State) (h : s.phase ≠ .done) :
    run (start s) = pay (Spindle.charge s) (run (start (Spindle.step s))) := by
  obtain ⟨p,⟨t,g⟩,⟨r,f⟩,w,k,⟨u,l⟩,y⟩ := s
  cases p with
  | done => exact False.elim (h rfl)
  | gather =>
    cases t with
    | nil =>
      rewrite [more]
      · rfl
      · simp [start,tick,getBit]
    | cons b t =>
      cases r with
      | nil =>
        rewrite [more,more,more,more]
        · simp only [pay,← Nat.add_assoc] <;> rfl
        all_goals simp [start,tick,getBit]
      | cons a r =>
        rewrite [more,more,more,more,more]
        · simp only [pay,← Nat.add_assoc] <;> rfl
        all_goals simp [start,tick,getBit]
  | deliver =>
    cases u with
    | nil =>
      rewrite [more]
      · rfl
      · simp [start,tick,getBit]
    | cons a u =>
      rewrite [more,more]
      · simp only [pay,← Nat.add_assoc] <;> rfl
      all_goals simp [start,tick,getBit]

theorem trace {s v : State} {j p : ℕ} (tr : Trace s j p v) :
    run (start s) = (v,p) := by
  induction tr with
  | stop s h =>
    have stop : (start s).pc = .stop := by simp only [start,h]
    rw [run,dif_pos stop] <;> simp only [start,h]
  | tick s h _ ih =>
    rw [cycle s h,ih] <;> rfl

def execute (s : State) := run (start s)

theorem execute_eq (s : State) : execute s = Spindle.run s := by
  exact trace (Spindle.run_trace s)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.cycle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.trace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.execute_eq
