import URMStreamReturnTape
import URMStreamSavedCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
open Linker Linker.Template Sequential
open TableTape.Tags (linkRows)
variable {w h n m : ℕ}

/-- Instrumentation only. Neither the next transition nor the choice
of an operand depends on these counters. -/
structure Bill where
  reads : ℕ
  gates : ℕ
  traffic : ℕ
  tests : ℕ
  extra : ℕ

def Bill.pay (a : Bill) (reads gates traffic tests : ℕ) : Bill :=
  ⟨a.reads+reads,a.gates+gates,a.traffic+traffic,a.tests+tests,a.extra⟩

def Bill.charge (a : Bill) (v : ℕ) : Bill := {a with extra := a.extra+v}

def Bill.fields {α β : Type} (a : Bill) (u : Tally (Readout α)) (x : Tally (Readout β)) :=
  a.pay (u.value.reads+x.value.reads) (u.gates+x.gates)
    (u.traffic+x.traffic) (u.control+x.control)

/-- Only the bit string is read to obtain operands. The parallel
list of gate annotations only contributes to the reported cost. -/
structure Saved where
  bits : List Bool
  counts : List ℕ

inductive Machine (w h n m : ℕ) where
  | down (buf : Buffer w h n m) (input live free : List Bool)
      (saved : Saved) (bill : Bill)
  | up (out : Output (Pool w h n m)) (input live free : List Bool)
      (saved : Saved) (bill : Bill)
  | done (out : Tally (Readout (Output (Pool w h n m))))
      (live free : List Bool) (saved : Saved) (extra : ℕ)
  | invalid

def dispatch (b : ℕ) (child : Output (Pool w h n m)) (s : List Bool) (a : Bill) :
    Option (Bool × Bool × Head) → Saved → Machine w h n m
  | some (false,true,p), saved =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.actions w n m)) [] [] u.value.rest
    let z := linkRows child.value.buf u.value.value (unary child.value.rows x.value.value)
    .up (chargeEarlier child.gates z) x.value.rest p.live p.free saved
      ((a.pay 0 0 4 2).fields u x)
  | some (true,false,p), saved =>
    -- Pop 10 and immediately overwrite its two cells with 11.
    let q := putPair true true p
    let z := stash child.value.rows saved.bits
    .down child.value.buf s q.live q.free ⟨z.1,child.gates::saved.counts⟩
      ((a.pay 0 0 8 2).charge z.2)
  | some (true,true,p), saved =>
    let y := reload w h n m saved.bits
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.nested
      (Marks.Head.actions w n m))) [] [] u.value.rest
    let z := linkRows child.value.buf u.value.value (binary (unpack y.value.value) child.value.rows x.value.value)
    .up (chargeEarlier (saved.counts.headD 0+child.gates) z) x.value.rest p.live p.free
      ⟨y.value.rest,saved.counts.tail⟩
      (((a.pay 0 0 4 2).fields u x).charge (y.value.reads+y.traffic+y.control))
  | some (false,false,p), saved =>
    .done ⟨⟨child,s,a.reads⟩,a.gates,a.traffic+4,a.tests+2⟩ p.live p.free saved a.extra
  | _, _ => .invalid

/-- The live bits are nearest first. A push writes the second bit,
advances, writes the first bit and advances again. Each pop takes
two left steps, reading after each. Thus a pair costs four units
of traffic in either direction and two decisions on return.
Codes in pop order are 00 stop, 01 unary, 10 left, 11 right. -/
def step (b : ℕ) : Machine w h n m → Machine w h n m
  | .down buf (false::false::s) l r saved a =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.actions w n m) [] [] u.value.rest
    let z := linkRows buf u.value.value (x.value.value.map (startTask h))
    .up z x.value.rest l r saved ((a.pay 2 0 0 2).fields u x)
  | .down buf (true::false::s) l r saved a =>
    let p := putPair false true ⟨l,r⟩
    .down buf s p.live p.free saved (a.pay 2 0 4 2)
  | .down buf (true::true::s) l r saved a =>
    let p := putPair true false ⟨l,r⟩
    .down buf s p.live p.free saved (a.pay 2 0 4 2)
  | .up child s l r saved a => dispatch b child s a (getPair ⟨l,r⟩) saved
  | .done out l r saved extra => .done out l r saved extra
  | _ => .invalid

/-- Observe a fixed number of transitions. A halted state is stable.
The transition itself never consults a depth or a step count. -/
def run (b : ℕ) : ℕ → Machine w h n m → Machine w h n m
  | 0, z => z
  | i+1, z => run b i (step b z)

theorem run_add (b i j : ℕ) (z : Machine w h n m) :
    run b (i+j) z = run b j (run b i z) := by
  induction i generalizing z with
  | zero => simp only [zero_add,run]
  | succ i ih =>
    rw [Nat.succ_add]
    exact ih (step b z)

theorem run_one (b : ℕ) (z : Machine w h n m) : run b 1 z = step b z := rfl

theorem run_done (b j : ℕ) (out : Tally (Readout (Output (Pool w h n m))))
    (l r : List Bool) (saved : Saved) (extra : ℕ) :
    run b j (.done out l r saved extra) = .done out l r saved extra := by
  induction j <;> simp_all only [run,step]

/-- One down step per node, with a return for each proper descendant.
The last up step belongs to the caller. -/
def span {b : ℕ} : Script b w n m → ℕ
  | .leaf _ _ => 1
  | .one c _ _ => 1 + span c + 1
  | .two l r _ _ => 1 + span l + 1 + span r + 1

theorem span_eq {b : ℕ} (data : Script b w n m) : span data + 1 = 2*nodes data := by
  induction data <;> simp only [span,nodes] <;> omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.run_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.run_one
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.run_done
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Returns.span_eq
