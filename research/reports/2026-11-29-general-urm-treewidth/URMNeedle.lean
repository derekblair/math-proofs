import URMSpindleReuse

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle
open Forest.Stream.Returns (Head putBit getBit)

inductive Point where
  | clock | renew | read | save (b : Bool) | hold (b : Bool)
  | deliver | send (b : Bool) | stop
  deriving DecidableEq

structure Frame where
  pc : Point
  data : State

def start (s : State) : Frame :=
  match s.phase with
  | .gather => ⟨.clock,s⟩
  | .deliver => ⟨.deliver,s⟩
  | .done => ⟨.stop,s⟩

/-- A single head operation. Only a successful read visits save.
The held head receives a bit in either case. -/
def tick (x : Frame) : ℕ × Frame :=
  let s := x.data
  match x.pc with
  | .clock =>
    match getBit s.timer with
    | none => (1,⟨.deliver,{s with phase := .deliver}⟩)
    | some (_,h) => (3,⟨.renew,{s with timer := h}⟩)
  | .renew => (2,⟨.read,{s with renewed := putBit true s.renewed}⟩)
  | .read =>
    match getBit s.source with
    | none => (1,⟨.hold false,s⟩)
    | some (b,h) => (3,⟨.save b,{s with source := h}⟩)
  | .save b => (2,⟨.hold b,{s with saved := putBit b s.saved}⟩)
  | .hold b => (2,⟨.clock,{s with held := putBit b s.held}⟩)
  | .deliver =>
    match getBit s.held with
    | none => (1,⟨.stop,{s with phase := .done}⟩)
    | some (b,h) => (3,⟨.send b,{s with held := h}⟩)
  | .send b => (2,⟨.deliver,{s with ordered := putBit b s.ordered}⟩)
  | .stop => (0,x)

def rank (x : Frame) :=
  let a := 2*x.data.held.live.length
  let j := 7*x.data.timer.live.length+a
  match x.pc with
  | .clock => j+2
  | .renew => j+8
  | .read => j+7
  | .save _ => j+6
  | .hold _ => j+5
  | .deliver => a+1
  | .send _ => a+2
  | .stop => 0

theorem tick_lt (x : Frame) (h : x.pc ≠ .stop) : rank (tick x).2 < rank x := by
  obtain ⟨p,s,⟨t,g⟩,⟨r,f⟩,w,k,⟨u,l⟩,y⟩ := x
  change p ≠ .stop at h
  cases p with
  | stop => exact False.elim (h rfl)
  | clock => cases t <;> simp only [tick,rank,getBit,List.length_cons,List.length_nil] <;> omega
  | read => cases r <;> simp only [tick,rank,getBit] <;> omega
  | deliver => cases u <;> simp only [tick,rank,getBit,List.length_cons,List.length_nil] <;> omega
  | renew | save | hold | send =>
    simp only [tick,rank,putBit,List.length_cons] <;> omega

def pay (p : ℕ) (v : State × ℕ) := (v.1,p+v.2)

def run (x : Frame) : State × ℕ :=
  if h : x.pc = .stop then (x.data,0)
  else pay (tick x).1 (run (tick x).2)
termination_by rank x
decreasing_by exact tick_lt x h

theorem more (x : Frame) (h : x.pc ≠ .stop) :
    run x = pay (tick x).1 (run (tick x).2) := by
  rw [run,dif_neg h]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.tick_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Spindle.Needle.more
