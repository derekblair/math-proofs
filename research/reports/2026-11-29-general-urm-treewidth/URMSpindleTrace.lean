import URMSpindleHead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- Only the control state decides whether to continue. The
natural measure is confined to the termination proof. -/
def run (s : State) : State × ℕ :=
  if h : s.phase = .done then (s,0)
  else
    let z := run (step s)
    (z.1,charge s+z.2)
termination_by remaining s
decreasing_by
  have e := remaining_step s h
  omega

/-- Count transitions and bit work separately. -/
inductive Trace : State → ℕ → ℕ → State → Prop where
  | stop (s : State) (h : s.phase = .done) : Trace s 0 0 s
  | tick (s : State) (h : s.phase ≠ .done) {j p : ℕ} {u : State}
      (tail : Trace (step s) j p u) : Trace s (j+1) (charge s+p) u

theorem run_trace (s : State) :
    Trace s (remaining s) (run s).2 (run s).1 := by
  generalize e : remaining s = j
  induction j generalizing s with
  | zero =>
    have h : s.phase = .done := by
      by_contra ne
      have a := remaining_step s ne
      omega
    rw [run,dif_pos h]
    exact Trace.stop s h
  | succ j ih =>
    have h : s.phase ≠ .done := by
      intro eq
      simp only [remaining,eq] at e
      omega
    have a := remaining_step s h
    rw [run,dif_neg h]
    exact Trace.tick s h (ih (step s) (by omega))

def reserve (s : State) : ℕ :=
  match s.phase with
  | .gather => 17*s.timer.live.length+5*s.held.live.length+2
  | .deliver => 5*s.held.live.length+1
  | .done => 0

theorem charge_step (s : State) : charge s+reserve (step s) ≤ reserve s := by
  obtain ⟨p,⟨c,f⟩,⟨r,a⟩,w,k,⟨x,g⟩,y⟩ := s
  cases p with
  | done => exact le_rfl
  | gather =>
    cases c <;> cases r <;>
      simp only [charge,reserve,step,getBit,putBit,List.length_nil,List.length_cons] <;> omega
  | deliver =>
    cases x <;> simp only [charge,reserve,step,getBit,List.length_nil,List.length_cons] <;> omega

theorem trace_le {s u : State} {j p : ℕ} (h : Trace s j p u) : p ≤ reserve s := by
  induction h with
  | stop => exact Nat.zero_le _
  | @tick s _ _ _ _ _ ih =>
    have e := charge_step s
    omega

theorem cost_le (timer : List Bool) (h : Cursor) :
    (run (initial timer h)).2 ≤ 17*timer.length+2 := by
  simpa only [initial,reserve,List.length_nil,mul_zero,add_zero] using
    trace_le (run_trace (initial timer h))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.run_trace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.charge_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.trace_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.cost_le
