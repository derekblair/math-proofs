import URMRibbonCapacity
import URMStreamReturnTape

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
open Forest.Stream.Returns (Head putBit getBit)
open HeadTape (Cursor)

inductive Phase where
  | gather
  | deliver
  | done
  deriving DecidableEq

/-- Each head retains the cells it vacated. Its live side ends
at the top bit. The source and timer may both start empty. -/
structure State where
  phase : Phase
  timer : Head
  source : Head
  saved : Head
  renewed : Head
  held : Head
  ordered : Head

def initial (timer : List Bool) (h : Cursor) : State :=
  ⟨.gather,⟨timer,[]⟩,⟨h.src,[]⟩,⟨h.saved,[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩

/-- Missing input produces a zero on scratch and leaves both
source heads alone. Only real bits enter the return stack. -/
def sample (r w : Head) : Bool × Head × Head :=
  match getBit r with
  | none => (false,r,w)
  | some (b,q) => (b,q,putBit b w)

/-- One synchronous transition uses at most one observation or
push per tape. The last state is absorbing for prefix bounds. -/
def step : State → State
  | ⟨.gather,c,r,w,k,x,y⟩ =>
    match getBit c with
    | none => ⟨.deliver,c,r,w,k,x,y⟩
    | some (_,d) =>
      let z := sample r w
      ⟨.gather,d,z.2.1,z.2.2,putBit true k,putBit z.1 x,y⟩
  | ⟨.deliver,c,r,w,k,x,y⟩ =>
    match getBit x with
    | none => ⟨.done,c,r,w,k,x,y⟩
    | some (b,q) => ⟨.deliver,c,r,w,k,q,putBit b y⟩
  | ⟨.done,c,r,w,k,x,y⟩ => ⟨.done,c,r,w,k,x,y⟩

/-- An observed pop costs three on success and one on failure.
A push costs two. The meter uses the observations of this step. -/
def charge : State → ℕ
  | ⟨.gather,⟨[],_⟩,_,_,_,_,_⟩ => 1
  | ⟨.gather,⟨_::_,_⟩,⟨[],_⟩,_,_,_,_⟩ => 8
  | ⟨.gather,⟨_::_,_⟩,⟨_::_,_⟩,_,_,_,_⟩ => 12
  | ⟨.deliver,_,_,_,_,⟨[],_⟩,_⟩ => 1
  | ⟨.deliver,_,_,_,_,⟨_::_,_⟩,_⟩ => 5
  | ⟨.done,_,_,_,_,_,_⟩ => 0

def remaining (s : State) : ℕ :=
  match s.phase with
  | .gather => 2*s.timer.live.length+s.held.live.length+2
  | .deliver => s.held.live.length+1
  | .done => 0

theorem remaining_step (s : State) (h : s.phase ≠ .done) :
    remaining (step s)+1 = remaining s := by
  obtain ⟨p,⟨c,f⟩,r,w,k,⟨x,g⟩,y⟩ := s
  cases p with
  | done => exact False.elim (h rfl)
  | gather =>
    cases c <;> simp only [remaining,step,getBit,putBit,List.length_nil,List.length_cons] <;> omega
  | deliver =>
    cases x <;> rfl

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.remaining_step
