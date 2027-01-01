import URMIndexBound
import URMJobMeter

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open Returns Linker Sequential KeyBits.Canon
open OperandTape (Device)
variable {b w h n m : ℕ}

abbrev Reading (w h n m : ℕ) := (Device w h n m × ℕ) × ℕ

/-- State and old job measurement agree exactly. The last component
counts only the new table accesses. -/
def Agrees (z : Reading w h n m) (old : Device w h n m × ℕ) :=
  z.1 = old ∧ z.2 ≤ 15*old.2^2

def through (s : Buffer w h n m) (us : List (Payload b)) (js : List (Linker.Task w h n m))
    (next : Output (Pool w h n m) → Device w h n m) : Reading w h n m :=
  let z := gather s us js []
  ((next z.jobs.out,z.jobs.work),z.cost)

theorem through_agrees (s : Buffer w h n m) (us : List (Payload b))
    (js : List (Linker.Task w h n m)) (next : Output (Pool w h n m) → Device w h n m) :
    Agrees (through s us js next)
      (next (JobTape.gather s us js).out,(JobTape.gather s us js).work) := by
  rw [through,gather_eq]
  exact ⟨rfl,cost_le s us js⟩

/-- A left return still saves the operands. Only the unary and
right returns execute a local batch. -/
def onReturn (b : ℕ) (child : Output (Pool w h n m)) (s : List Bool) (a : Bill)
    (saved : Saved) (f : List Bool) : Option (Bool × Bool × Head) → Reading w h n m
  | some (false,true,p) =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.actions w n m)) [] [] u.value.rest
    through child.value.buf u.value.value (unary child.value.rows x.value.value) fun out =>
      (.up (chargeEarlier child.gates out) x.value.rest p.live p.free saved
        ((a.pay 0 0 4 2).fields u x),f)
  | some (true,true,p) =>
    let y := OperandTape.restore w h n m saved.bits f [] 0
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.nested
      (Marks.Head.actions w n m))) [] [] u.value.rest
    through child.value.buf u.value.value (binary (unpack y.args) child.value.rows x.value.value)
      fun out =>
        (.up (chargeEarlier (saved.counts.headD 0+child.gates) out) x.value.rest p.live p.free
          ⟨y.pos.live,saved.counts.tail⟩ (((a.pay 0 0 4 2).fields u x).charge y.cost),y.pos.free)
  | code => (OperandTape.route b child s a saved f code,0)

theorem return_agrees (b : ℕ) (child : Output (Pool w h n m)) (s : List Bool) (a : Bill)
    (saved : Saved) (f : List Bool) (code : Option (Bool × Bool × Head)) :
    Agrees (onReturn b child s a saved f code) (OperandTape.route b child s a saved f code) := by
  rcases code with _ | code
  · exact ⟨rfl,Nat.zero_le _⟩
  obtain ⟨i,j,p⟩ := code
  cases i <;> cases j
  · exact ⟨rfl,Nat.zero_le _⟩
  · simp only [onReturn,OperandTape.route]
    apply through_agrees
  · exact ⟨rfl,Nat.zero_le _⟩
  · simp only [onReturn,OperandTape.route]
    apply through_agrees

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.through_agrees
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.return_agrees
