import URMSpindleSpace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- The free sides of all six heads may contain stale bits. -/
def armed (s : State) :=
  s.phase = .gather ∧ s.renewed.live = [] ∧ s.held.live = [] ∧ s.ordered.live = []

def cleared (s : State) :=
  s.phase = .done ∧ s.timer.live = [] ∧ s.held.live = []

def orderly (s : State) : Prop :=
  match s.phase with
  | .gather => True
  | .deliver => s.timer.live = []
  | .done => s.timer.live = [] ∧ s.held.live = []

theorem orderly_step (s : State) (h : orderly s) : orderly (step s) := by
  obtain ⟨p,⟨c,f⟩,r,w,k,⟨x,g⟩,y⟩ := s
  cases p with
  | done => exact h
  | gather =>
    cases c with
    | nil => rfl
    | cons => exact True.intro
  | deliver =>
    cases x with
    | nil => exact ⟨h,rfl⟩
    | cons => exact h

theorem cleared_trace {s u : State} {j p : ℕ} (tr : Trace s j p u)
    (h : orderly s) : cleared u := by
  induction tr with
  | stop s eq =>
    simp only [orderly,eq] at h
    exact ⟨eq,h⟩
  | @tick s _ _ _ _ _ ih => exact ih (orderly_step s h)

theorem reuse (s : State) (ready : armed s) :
    let z := run s
    cleared z.1 ∧ observe z.1 = takeField s.timer.live (cursor s) ∧
      z.2 ≤ 17*s.timer.live.length+2 := by
  obtain ⟨p,k,x,y⟩ := ready
  refine ⟨cleared_trace (run_trace s) (by simp only [orderly,p]),?_,?_⟩
  · rw [trace_result (run_trace s)]
    simp only [target,p,k,x,y,List.length_nil,List.append_nil,takeField] <;> rfl
  · simpa only [reserve,p,x,List.length_nil,mul_zero,add_zero] using trace_le (run_trace s)

theorem reuse_space (s : State) (ready : armed s) (j : ℕ) :
    footprint (after j s) ≤ footprint s+4*s.timer.live.length := by
  refine le_trans (Nat.le_add_right _ _) ((after_space j s).trans ?_)
  simp only [credit,ready.2.2.1,List.length_nil,add_zero] <;> exact le_rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.orderly_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.cleared_trace
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.reuse
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.reuse_space
