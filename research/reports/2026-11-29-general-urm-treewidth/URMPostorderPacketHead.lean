import URMPostorderBitRun

namespace URMBitRun.Packet

/-- A fixed controller for the three terminated unary fields of Packet.bits
and its m rows of 2*p+w+3 bits. No length is supplied to the controller.
A natural field is a unary stack, initially empty except for three marks
on the row clock. 'extra' adds the second endpoint tick. -/
inductive Mode where
  | name | extra | weight | count | row | copy | restore | turn | done
  deriving DecidableEq, Repr

structure State where
  pc : Mode
  input : List Bool
  p : Nat := 0
  w : Nat := 0
  m : Nat := 0
  todo : Nat := 0
  clock : Nat := 3
  spent : Nat := 0
  rev : List Bool := []
  data : List Bool := []
  deriving DecidableEq, Repr

def start (bits : List Bool) : State := {pc := .name, input := bits}

def step (s : State) : Option State :=
  match s.pc with
  | .name => match s.input with
    | [] => none
    | false::xs => some {s with pc := .weight, input := xs}
    | true::xs => some {s with pc := .extra, input := xs, p := s.p+1, clock := s.clock+1}
  | .extra => some {s with pc := .name, clock := s.clock+1}
  | .weight => match s.input with
    | [] => none
    | false::xs => some {s with pc := .count, input := xs}
    | true::xs => some {s with input := xs, w := s.w+1, clock := s.clock+1}
  | .count => match s.input with
    | [] => none
    | false::xs => some {s with pc := .row, input := xs}
    | true::xs => some {s with input := xs, m := s.m+1, todo := s.todo+1}
  | .row => match s.todo with
    | 0 => some {s with pc := .turn}
    | n+1 => some {s with pc := .copy, todo := n}
  | .copy => match s.clock with
    | 0 => some {s with pc := .restore}
    | n+1 => match s.input with
      | [] => none
      | b::xs => some {s with input := xs, clock := n, spent := s.spent+1, rev := b::s.rev}
  | .restore => match s.spent with
    | 0 => some {s with pc := .row}
    | n+1 => some {s with spent := n, clock := s.clock+1}
  | .turn => match s.rev with
    | [] => some {s with pc := .done}
    | b::xs => some {s with rev := xs, data := b::s.data}
  | .done => none

/-- All nine stacks, counting also the untouched input, plus four control bits. -/
def cells (s : State) :=
  s.input.length + s.p + s.w + s.m + s.todo + s.clock + s.spent +
  s.rev.length + s.data.length + 4

theorem step_growth (s t : State) (e : step s = some t) : cells t ≤ cells s + 1 := by
  unfold step at e
  split at e <;> repeat' split at e
  all_goals simp only [Option.some.injEq, reduceCtorEq] at e
  all_goals first | contradiction | (subst t; simp only [cells, *, List.length_cons]; omega)

/-- Includes prefixes cut in the middle of a row or a counter reset. -/
theorem storage {bits : List Bool} {n : Nat} {s : State}
    (run : Run step (start bits) n s) : cells s ≤ bits.length + 7 + n :=
  run.growth cells step_growth

end URMBitRun.Packet

#print axioms URMBitRun.Packet.step
#print axioms URMBitRun.Packet.step_growth
#print axioms URMBitRun.Packet.storage
