import URMDecisionPair

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

namespace SerialPair

inductive State where
  | read (x : Out)
  | deliver (x : Out)
  | done (x : Out)

def data : State → Out
  | .read x => x
  | .deliver x => x
  | .done x => x

/-- Each live transition tests or pops at most once on a head,
and pushes at most once on a different head. -/
def tick (o : Mode) : State → State
  | .read x =>
    match getBit x.left with
    | none => .deliver {x with work := x.work+1}
    | some (b,t) =>
      let a := Spindle.popZero x.right
      let z := signal o b a.bit x.carry
      .read ⟨t,a.head,putBit z.1 x.temp,z.2,x.work+(6+a.work+gates o)⟩
  | .deliver x =>
    match getBit x.temp with
    | none => .done {x with work := x.work+1}
    | some (b,t) => .deliver {x with left := putBit b x.left, temp := t, work := x.work+5}
  | .done x => .done x

def steps : State → ℕ
  | .read x => 2*x.left.live.length+x.temp.live.length+2
  | .deliver x => x.temp.live.length+1
  | .done _ => 0

theorem tick_steps (o : Mode) (s : State) : steps (tick o s) = steps s-1 := by
  cases s with
  | done => rfl
  | read x =>
    obtain ⟨⟨l,f⟩,r,t,c,w⟩ := x
    cases l <;> simp only [steps,tick,getBit,putBit,List.length_cons,List.length_nil] <;> omega
  | deliver x =>
    obtain ⟨l,r,⟨t,f⟩,c,w⟩ := x
    cases t <;> simp only [steps,tick,getBit,List.length_cons,List.length_nil] <;> omega

def after (o : Mode) : ℕ → State → State
  | 0, s => s
  | j+1, s => after o j (tick o s)

theorem after_steps (o : Mode) (j : ℕ) (s : State) :
    steps (after o j s) = steps s-j := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [after,ih,tick_steps]
    omega

end SerialPair

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.tick_steps
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.SerialPair.after_steps
