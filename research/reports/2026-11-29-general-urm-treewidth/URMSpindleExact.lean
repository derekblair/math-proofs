import URMSpindleSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- Every unfilled source position replaces a successful pop and
a push on the return tape by a single failed observation. -/
def missing (s : State) : ℕ :=
  match s.phase with
  | .gather => s.timer.live.length-s.source.live.length
  | _ => 0

theorem exact_step (s : State) :
    charge s+reserve (step s)+4*missing s = reserve s+4*missing (step s) := by
  obtain ⟨p,⟨c,f⟩,⟨r,a⟩,w,k,⟨x,g⟩,y⟩ := s
  cases p with
  | done => rfl
  | gather =>
    cases c <;> cases r <;>
      simp only [charge,reserve,missing,step,sample,getBit,putBit,
        List.length_nil,List.length_cons] <;> omega
  | deliver =>
    cases x <;>
      simp only [charge,reserve,missing,step,getBit,List.length_nil,List.length_cons] <;> omega

theorem exact_trace {s u : State} {j p : ℕ} (h : Trace s j p u) :
    p+4*missing s = reserve s := by
  induction h with
  | stop s eq => simp only [missing,reserve,eq,mul_zero,add_zero]
  | @tick s _ _ _ _ _ ih =>
    have e := exact_step s
    omega

theorem exact_work (timer : List Bool) (h : Cursor) :
    (run (initial timer h)).2 + 4*(timer.length-h.src.length) = 17*timer.length+2 := by
  simpa only [initial,missing,reserve,List.length_nil,mul_zero,add_zero] using
    exact_trace (run_trace (initial timer h))

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.exact_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.exact_trace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.exact_work
