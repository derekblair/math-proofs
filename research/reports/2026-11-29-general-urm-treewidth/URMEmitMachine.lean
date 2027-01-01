import URMCodeGates
import URMSpindleSpace
import URMFrameCursor

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
open Stream.Returns (Head getBit putBit)
open Sequential.Serial.Ribbon.Spindle (cells)
open Sequential.Serial.Memory.Frame (marks marks_succ)

/-- Five opcodes in prefix order. For each mark put the bits on the
program stack in reverse order, starting with the final conjunction. -/
def row : List Bool := [false,false, false,true, true,false, true,true,false, true,true,true]

inductive Phase where
  | build
  | w12 | w11 | w10 | w9 | w8 | w7 | w6 | w5 | w4 | w3 | w2 | w1
  | first | second (a : Bool) | third
  | liveL | liveR (a : Bool) | differ (a b : Bool)
  | usedL | usedR (a : Bool) | overlap (a b : Bool)
  | combine | invert | collect | done
  deriving DecidableEq

/-- The counters are observers. No branch consults them. -/
structure Frame where
  pc : Phase
  timer : Head
  code : Head
  left : Head
  right : Head
  used : Head
  other : Head
  bad : Bool
  both : Bool
  ok : Bool
  actions : ℕ
  work : ℕ
  gates : ℕ

def move (s : Frame) (p : Phase) (w : ℕ) :=
  {s with pc := p, actions := s.actions+1, work := s.work+w}

def write (s : Frame) (b : Bool) (p : Phase) :=
  {(move s p 2) with code := putBit b s.code}

def gate (s : Frame) := {(move s .first 1) with gates := s.gates+1}

def fetch (s : Frame) (k : Bool → Phase) : Frame :=
  match getBit s.code with
  | none => move s .done 1
  | some (b,h) => {(move s (k b) 3) with code := h}

/-- 00 reads two activity bits for XOR, 01 two coverage bits for AND.
10 disjoins the results, 110 inverts, 111 folds into the answer.
A failed first fetch terminates. Other empty reads terminate early
on malformed data. The construction below never takes those exits. -/
def tick (s : Frame) : Frame :=
  match s.pc with
  | .build =>
    match getBit s.timer with
    | none => move s .first 1
    | some (_,h) => {(move s .w12 3) with timer := h}
  | .w12 => write s true .w11
  | .w11 => write s true .w10
  | .w10 => write s true .w9
  | .w9 => write s false .w8
  | .w8 => write s true .w7
  | .w7 => write s true .w6
  | .w6 => write s false .w5
  | .w5 => write s true .w4
  | .w4 => write s true .w3
  | .w3 => write s false .w2
  | .w2 => write s false .w1
  | .w1 => write s false .build
  | .first => fetch s .second
  | .second false => fetch s (fun b => match b with | true => .usedL | false => .liveL)
  | .second true => fetch s (fun b => match b with | true => .third | false => .combine)
  | .third => fetch s (fun b => match b with | true => .collect | false => .invert)
  | .liveL =>
    match getBit s.left with
    | none => move s .done 1
    | some (a,h) => {(move s (.liveR a) 3) with left := h}
  | .liveR a =>
    match getBit s.right with
    | none => move s .done 1
    | some (b,h) => {(move s (.differ a b) 3) with right := h}
  | .differ a b => {(gate s) with bad := Bool.xor a b}
  | .usedL =>
    match getBit s.used with
    | none => move s .done 1
    | some (a,h) => {(move s (.usedR a) 3) with used := h}
  | .usedR a =>
    match getBit s.other with
    | none => move s .done 1
    | some (b,h) => {(move s (.overlap a b) 3) with other := h}
  | .overlap a b => {(gate s) with both := a && b}
  | .combine => {(gate s) with bad := s.bad || s.both}
  | .invert => {(gate s) with bad := Bool.xor s.bad true}
  | .collect => {(gate s) with ok := s.ok && s.bad}
  | .done => s

def after : ℕ → Frame → Frame
  | 0, s => s
  | i+1, s => after i (tick s)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.CodeGen.Emit
