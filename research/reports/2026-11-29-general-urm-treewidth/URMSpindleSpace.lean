import URMSpindleRead

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

/-- Count even the written cells on the free side of each head. -/
def cells (h : Head) := h.live.length+h.free.length

def footprint (s : State) :=
  cells s.timer+cells s.source+cells s.saved+cells s.renewed+cells s.held+cells s.ordered

/-- One slot allows fresh cells on the saved, renewed, scratch
and ordered tapes. A pending scratch bit needs only delivery. -/
def credit (s : State) := 4*s.timer.live.length+s.held.live.length

theorem step_space (s : State) :
    footprint (step s)+credit (step s) ≤ footprint s+credit s := by
  obtain ⟨p,⟨c,f⟩,⟨r,a⟩,w,k,⟨x,g⟩,y⟩ := s
  cases p with
  | done => exact le_rfl
  | gather =>
    cases c with
    | nil => exact le_rfl
    | cons b c =>
      cases r <;>
        simp only [step,sample,getBit,putBit,footprint,credit,cells,
          List.length_cons,List.length_tail,List.length_nil] <;> omega
  | deliver =>
    cases x with
    | nil => exact le_rfl
    | cons b x =>
      simp only [step,getBit,putBit,footprint,credit,cells,
        List.length_cons,List.length_tail]
      omega

/-- Observe a prefix externally. No count is supplied to the driver. -/
def after : ℕ → State → State
  | 0, s => s
  | j+1, s => after j (step s)

theorem trace_end {s u : State} {j p : ℕ} (h : Trace s j p u) :
    after j s = u := by
  induction h with
  | stop => rfl
  | @tick _ _ _ _ _ _ ih => exact ih

theorem after_space (j : ℕ) (s : State) :
    footprint (after j s)+credit (after j s) ≤ footprint s+credit s := by
  induction j generalizing s with
  | zero => exact le_rfl
  | succ j ih => exact (ih (step s)).trans (step_space s)

theorem prefix_space (timer : List Bool) (h : Cursor) (j : ℕ) :
    footprint (after j (initial timer h)) ≤ h.saved.length+h.src.length+5*timer.length := by
  refine le_trans (Nat.le_add_right _ _) ((after_space j (initial timer h)).trans ?_)
  simp only [initial,footprint,credit,cells,List.length_nil]
  omega

theorem run_space (timer : List Bool) (h : Cursor) :
    footprint (run (initial timer h)).1 ≤ h.saved.length+h.src.length+5*timer.length := by
  rw [← trace_end (run_trace (initial timer h))]
  exact prefix_space timer h _

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.step_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.trace_end
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.after_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.prefix_space
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.run_space
