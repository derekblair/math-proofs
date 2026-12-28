import URMRibbonTrial

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks marks_succ)

/-- Turn the initial decision stack into a renewed stack and
a marker followed by one zero for each decision. -/
def seedMarker : List Bool → List Bool → List Bool → List Bool × List Bool
  | [], out, zeros => (out,true::zeros)
  | _::xs, out, zeros => seedMarker xs (true::out) (false::zeros)

theorem seed_eq (m i j : ℕ) :
    seedMarker (marks m) (marks i) (Pulse.pad j []) =
      (marks (i+m),true::Pulse.pad (j+m) []) := by
  induction m generalizing i j with
  | zero => rfl
  | succ m ih =>
    have step : false::Pulse.pad j [] = Pulse.pad (j+1) [] := rfl
    rw [marks_succ m,seedMarker,← marks_succ i,step,ih]
    rw [show i+1+m = i+m.succ by omega,show j+1+m = j+m.succ by omega]

def marker (xs : List Bool) := seedMarker xs [] []

theorem marker_eq (m : ℕ) : marker (marks m) = (marks m,Pulse.tape m 0) := by
  have h := seed_eq m 0 0
  simp only [zero_add] at h
  exact h

structure Shift (m : ℕ) where
  bits : Bus m
  tape : List Bool
  supply : Supply

/-- Borrow the evaluator's edge timer for the marker read.
Restore the marker by exhaustion before advancing it one place. -/
def move (m : ℕ) (s : List Bool) (a : Supply) : Shift m :=
  let v := takeField a.timers.edges ⟨[],s⟩
  let k := { a.timers with edges := v.timer }
  ⟨(pull m v.bits).value,false::home v.head,{a with timers := k}⟩

theorem move_eq (n m r p : ℕ) (t b s : List Bool) :
    move m s (ready n m r t b p) =
      ⟨(Pulse.shift m s).1,(Pulse.shift m s).2,ready n m r t b p⟩ := by
  have h := pull_spec m (HeadTape.draw m ⟨[],s⟩).1 []
  rw [List.append_nil] at h
  have back := (HeadTape.draw_spec m ⟨[],s⟩).2.2.1
  simp only [move,ready,kit,field_eq,h,home_eq,back,Pulse.shift,HeadTape.read_home]
  <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.seed_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.marker_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.move_eq
