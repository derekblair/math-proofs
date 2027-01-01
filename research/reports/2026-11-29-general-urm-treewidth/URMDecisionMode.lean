import URMSpindleSplitClip
import URMRawIndex

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

/-- The alternatives fit in fixed control. The argument of
a switch or gated addition is latched for an entire pass. -/
inductive Mode where
  | raiseBit
  | lowerBit
  | switch (take : Bool)
  | subtract
  | credit (take : Bool)
  | plus
  | joint (left right : Bool)

def gates : Mode → ℕ
  | .raiseBit => 1
  | .lowerBit => 2
  | .switch _ => 3
  | .subtract => 6
  | .credit _ => 6
  | .plus => 5
  | .joint _ _ => 7

def signal (o : Mode) (x y c : Bool) : Bool × Bool :=
  match o with
  | .raiseBit => (y || x,c)
  | .lowerBit => (y && !x,c)
  | .switch a => (HeadTape.muxBit a x y,c)
  | .subtract => (cell x (Bool.xor y true) c).value
  | .credit a => (cell (a && x) y c).value
  | .plus => (cell x y c).value
  | .joint a b => (cell (a && x) (b && y) c).value

/-- Specification only. The tape machine takes neither a width
nor a parallel input. -/
def expected {d : ℕ} (o : Mode) (x y : Bus d) (c : Bool) : List Bool × Bool :=
  let w : Bus d × Bool := match o with
    | .raiseBit => (Pulse.setAt x y,c)
    | .lowerBit => (Pulse.clearAt x y,c)
    | .switch a => ((selectBus d a x y).value,c)
    | .subtract => (ripple d x (Circuit.invert d y).value c).value
    | .credit a => (ripple d (mask d a x).value y c).value
    | .plus => (ripple d x y c).value
    | .joint a b => (ripple d (mask d a x).value (mask d b y).value c).value
  (List.ofFn w.1,w.2)

theorem expected_zero (o : Mode) (x y : Bus 0) (c : Bool) :
    expected o x y c = ([],c) := by
  cases o <;> simp only [expected,List.ofFn_zero,ripple]

theorem expected_next {d : ℕ} (o : Mode) (x y : Bus (d+1)) (c : Bool) :
    let u := signal o (x 0) (y 0) c
    let v := expected o (fun i : Fin d => x i.succ) (fun i => y i.succ) u.2
    expected o x y c = (u.1::v.1,v.2) := by
  cases o <;> simp only [expected,signal,Pulse.setAt,Pulse.clearAt,selectBus,
    HeadTape.muxBit,Circuit.invert,mask,ripple,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.expected_zero
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.expected_next
