import URMSpindleTrace

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

def cursor (s : State) : Cursor := ⟨s.saved.live,s.source.live⟩

/-- The number of renewals records the slot count, even when
the source was exhausted. No tape decision uses that count. -/
def observe (s : State) : Slice :=
  ⟨cursor s,s.renewed.live,s.ordered.live,s.renewed.live.length⟩

def read (timer : List Bool) (h : Cursor) : Slice :=
  observe (run (initial timer h)).1

/-- Reference answer with any pre-existing output suffix. -/
def target (s : State) : Slice :=
  match s.phase with
  | .gather =>
    let z := cut s.timer.live (cursor s) s.renewed.live s.held.live s.renewed.live.length
    {z with bits := z.bits ++ s.ordered.live}
  | .deliver => {observe s with bits := s.held.live.reverse ++ s.ordered.live}
  | .done => observe s

theorem target_step (s : State) : target (step s) = target s := by
  obtain ⟨p,⟨c,f⟩,⟨r,a⟩,w,k,⟨x,g⟩,y⟩ := s
  cases p with
  | done => rfl
  | gather =>
    cases c with
    | nil =>
      simp only [target,step,getBit,cut,HeadTape.restore_eq,List.append_nil,observe,cursor]
    | cons b c => cases r <;> rfl
  | deliver =>
    cases x with
    | nil => rfl
    | cons b x =>
      simp only [target,step,getBit,putBit,observe,cursor,List.reverse_cons,
        List.append_assoc,List.singleton_append]

theorem trace_result {s u : State} {j p : ℕ} (h : Trace s j p u) :
    observe u = target s := by
  induction h with
  | stop s eq => simp only [target,eq]
  | @tick s _ _ _ _ _ ih => exact ih.trans (target_step s)

theorem read_eq (timer : List Bool) (h : Cursor) :
    read timer h = takeField timer h := by
  unfold read
  rw [trace_result (run_trace (initial timer h))]
  simp only [target,initial,cursor,List.length_nil,List.append_nil,takeField] <;> rfl

theorem read_trace (timer : List Bool) (h : Cursor) :
    let s := initial timer h
    let z := run s
    Trace s (2*timer.length+2) z.2 z.1 ∧
      z.2 ≤ 17*timer.length+2 ∧ observe z.1 = takeField timer h := by
  exact ⟨run_trace _,cost_le timer h,read_eq timer h⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.target_step
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.trace_result
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.read_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.read_trace
