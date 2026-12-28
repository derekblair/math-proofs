import URMAttachBound
import URMIndexRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
open Returns Linker Sequential KeyBits.Canon
open OperandTape (Device)
variable {b w h n m : ℕ}

abbrev Reading (w h n m : ℕ) := IndexTape.Reading w h n m × ℕ

def through (s : Buffer w h n m) (a : Cursor b × ℕ)
    (next : Output (Pool w h n m) → Device w h n m) : Reading w h n m :=
  let z := finish s a.1
  (((next z.jobs.out,z.jobs.work),z.cost),a.2)

theorem through_eq (s : Buffer w h n m) (us : List (Payload b))
    (js : List (Linker.Task w h n m)) (d : ℕ)
    (next : Output (Pool w h n m) → Device w h n m) :
    through s (pump js (start us),d) next = (IndexTape.through s us js next,d) := by
  simp only [through,finish_pump,IndexTape.through]

/-- Unary returns load the child's operand ports. On a right
return the saved operands supply the outer stream, and only
the current child's operands are put on the replay stack. -/
def onReturn (b : ℕ) (child : Output (Pool w h n m)) (s : List Bool) (a : Bill)
    (saved : Saved) (f : List Bool) : Option (Bool × Bool × Head) → Reading w h n m
  | some (false,true,p) =>
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.actions w n m)) [] [] u.value.rest
    let v := single child.value.rows x.value.value (start u.value.value)
    through child.value.buf v fun out =>
      (.up (chargeEarlier child.gates out) x.value.rest p.live p.free saved
        ((a.pay 0 0 4 2).fields u x),f)
  | some (true,true,p) =>
    let y := OperandTape.restore w h n m saved.bits f [] 0
    let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
    let x := Marks.Head.drive (Marks.Head.nested (Marks.Head.nested
      (Marks.Head.actions w n m))) [] [] u.value.rest
    let v := paired y.args child.value.rows x.value.value (start u.value.value)
    through child.value.buf v fun out =>
      (.up (chargeEarlier (saved.counts.headD 0+child.gates) out) x.value.rest p.live p.free
        ⟨y.pos.live,saved.counts.tail⟩ (((a.pay 0 0 4 2).fields u x).charge y.cost),y.pos.free)
  | code => (IndexTape.onReturn b child s a saved f code,0)

theorem return_eq (b : ℕ) (child : Output (Pool w h n m)) (s : List Bool) (a : Bill)
    (saved : Saved) (f : List Bool) (code : Option (Bool × Bool × Head)) :
    (onReturn b child s a saved f code).1 = IndexTape.onReturn b child s a saved f code := by
  rcases code with _ | ⟨i,j,p⟩
  · rfl
  cases i <;> cases j <;>
    simp only [onReturn,single_eq,paired_eq,through_eq,IndexTape.onReturn]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.through_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Attach.return_eq
