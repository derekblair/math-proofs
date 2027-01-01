import URMRibbonExact

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Memory.Frame (marks marks_succ)

/-- One pass per score. The timer starts again with the two
flag positions. The work field retains the old copy charge,
with renewal accounted for separately. -/
def relay : List Bool → List Bool → Relay → Relay × List Bool
  | [], renewed, u => ({u with work := u.work+1},renewed)
  | _::xs, renewed, u =>
    relay xs (true::renewed)
      ⟨u.src.tail,u.src.headD false::u.saved,u.gates,u.work+5⟩

theorem relay_eq (s i : ℕ) (u : Relay) :
    relay (marks s) (marks i) u = (copyScore s u,marks (i+s)) := by
  induction s generalizing i u with
  | zero => rfl
  | succ s ih =>
    rw [marks_succ s,relay,← marks_succ i,ih,copyScore,show i+1+s = i+s.succ by omega]

def amend (timer : List Bool) (q d : Bool) (u : Relay) :=
  let l := u.src.headD false || q
  let r := u.src.tail.headD false && d
  relay timer.tail.tail [true,true] ⟨u.src.tail.tail,r::l::u.saved,u.gates+2,u.work+13⟩

theorem amend_eq (s : ℕ) (q d : Bool) (u : Relay) :
    amend (marks (2+s)) q d u = (send s q d u,marks (2+s)) := by
  have h : (marks (2+s)).tail.tail = marks s := by
    rw [show 2+s = s+1+1 by omega,marks_succ,marks_succ,List.tail_cons,List.tail_cons]
  rw [amend,h,show [true,true] = marks 2 by rfl,relay_eq,send]

def updateBank : List Bool → List Bool → List Bool → Relay → Relay × List Bool
  | q::qs, d::ds, timer, u =>
    let z := amend timer q d u
    updateBank qs ds z.2 z.1
  | _, _, timer, u => ({u with work := u.work+1},timer)

theorem update_eq (s : ℕ) (qs ds : List Bool) (u : Relay) :
    updateBank qs ds (marks (2+s)) u = (sendAll s qs ds u,marks (2+s)) := by
  induction qs generalizing ds u with
  | nil => rfl
  | cons q qs ih =>
    cases ds with
    | nil => rfl
    | cons d ds => simp only [updateBank,amend_eq,ih,sendAll]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.relay_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.amend_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.update_eq
