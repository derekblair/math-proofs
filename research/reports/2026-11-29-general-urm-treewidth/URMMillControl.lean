import URMDecisionPadding
import URMStorageArithmetic

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
open Forest.Stream.Returns (Head putBit getBit)

/-- Six heads and three latched bits. The initial zero row and every
product digit use the same two return stacks. -/
inductive Phase where
  | load
  | seed
  | back
  | pick
  | row (digit high low : Bool)
  | clear
  | halt

structure State where
  phase : Phase
  src : Head
  digits : Head
  base : Head
  acc : Head
  saved : Head
  out : Head

/-- Two successive carry chains run side by side. The lower
adder reads the *current* output bit of the doubling adder. -/
def column (b h l x z : Bool) : Bool × Bool × Bool :=
  let a := (cell z z h).value
  let c := (cell a.1 (b && x) l).value
  (c.1,a.2,c.2)

/-- One synchronized group of head actions. Failed reads of the
second operand are totalized with zero. They never occur from
the entry state. No width, instruction tape or clock input. -/
def move (s : State) : Option (ℕ × State) :=
  match s.phase with
  | .load =>
    match getBit s.src with
    | none => some (1,{s with phase := .seed})
    | some (b,t) => some (5,{s with src := t, digits := putBit b s.digits})
  | .seed =>
    match getBit s.base with
    | none => some (1,{s with phase := .back})
    | some (x,t) => some (7,{s with base := t, saved := putBit x s.saved,
      out := putBit false s.out})
  | .back =>
    match getBit s.saved with
    | none => some (1,{s with phase := .pick})
    | some (x,t) =>
      let v := Spindle.popZero s.out
      some (7+v.work,{s with saved := t, out := v.head,
        base := putBit x s.base, acc := putBit v.bit s.acc})
  | .pick =>
    match getBit s.digits with
    | none => some (1,{s with phase := .clear})
    | some (b,t) => some (3,{s with phase := .row b false false, digits := t})
  | .row b h l =>
    match getBit s.base with
    | none => some (1,{s with phase := .back})
    | some (x,t) =>
      let a := Spindle.popZero s.acc
      let c := column b h l x a.bit
      some (18+a.work,{s with phase := .row b c.2.1 c.2.2, base := t,
        acc := a.head, saved := putBit x s.saved, out := putBit c.1 s.out})
  | .clear =>
    match getBit s.base with
    | none => some (1,{s with phase := .halt})
    | some (_,t) => some (3,{s with base := t})
  | .halt => none

/-- A finite segment can stop at any control boundary. -/
inductive Path : State → ℕ → ℕ → State → Prop where
  | nil (s) : Path s 0 0 s
  | cons {s u v : State} {p j w : ℕ} (go : move s = some (p,u))
      (tail : Path u j w v) : Path s (1+j) (p+w) v

theorem Path.join {s u v : State} {j w k p : ℕ}
    (a : Path s j w u) (b : Path u k p v) : Path s (j+k) (w+p) v := by
  induction a with
  | nil => simpa only [zero_add] using b
  | cons go _ ih =>
    rw [add_assoc,add_assoc]
    exact Path.cons go (ih b)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.Mill.Path.join
