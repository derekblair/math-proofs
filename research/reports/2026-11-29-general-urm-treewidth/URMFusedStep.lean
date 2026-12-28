import URMFusedReady
import URMAttachRun

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open Returns Linker
open OperandTape (Device)
variable {w h n m : ℕ}

/-- No intermediate list between a field and its consumer. The
caller receives just the unread bits, bill and assembled pool. -/
def fields {α : Type} {f : Marks.Field α} {d : Marks.Head.Device f}
    (b : ℕ) (buf : Buffer w h n m) (s : List Bool) (a : Bill) (k : Sink d Loaded)
    (next : List Bool → Bill → Output (Pool w h n m) → Device w h n m) : Attach.Reading w h n m :=
  let u := drive (keySink b) initial [] [] s
  let x := drive k ⟨u.value.value,0⟩ [] [] u.value.rest
  Attach.through buf (ready b x.value.value) (next x.value.rest (a.fields u x))

theorem fields_eq {α : Type} {f : Marks.Field α} {d : Marks.Head.Device f}
    (b : ℕ) (buf : Buffer w h n m) (s : List Bool) (a : Bill) (k : Sink d Loaded)
    (next : List Bool → Bill → Output (Pool w h n m) → Device w h n m) :
    fields b buf s a k next =
      let u := Marks.Head.drive (Marks.Head.payloads b) [] [] s
      let x := Marks.Head.drive d [] [] u.value.rest
      Attach.through buf (ready b (k.send (fromKeys u.value.value) x.value.value))
        (next x.value.rest (a.fields u x)) := by
  simp only [fields,drive_eq,replace,keys_eq,fromKeys,Bill.fields]

def onReturn (b : ℕ) (child : Output (Pool w h n m)) (s : List Bool) (a : Bill)
    (saved : Saved) (f : List Bool) : Option (Bool × Bool × Head) → Attach.Reading w h n m
  | some (false,true,p) =>
    fields b child.value.buf s (a.pay 0 0 4 2) (unarySink child.value.rows) fun rest bill out =>
      (.up (chargeEarlier child.gates out) rest p.live p.free saved bill,f)
  | some (true,true,p) =>
    let y := OperandTape.restore w h n m saved.bits f [] 0
    fields b child.value.buf s (a.pay 0 0 4 2) (joinSink y.args child.value.rows)
      fun rest bill out =>
        (.up (chargeEarlier (saved.counts.headD 0+child.gates) out) rest p.live p.free
          ⟨y.pos.live,saved.counts.tail⟩ (bill.charge y.cost),y.pos.free)
  | code => (IndexTape.onReturn b child s a saved f code,0)

def advance (b : ℕ) : Device w h n m → Attach.Reading w h n m
  | (.down buf (false::false::s) l r saved a,f) =>
    fields b buf s (a.pay 2 0 0 2) (seedSink (w := w) (h := h) (n := n) (m := m) id)
      fun rest bill out => (.up out rest l r saved bill,f)
  | (.up child s l r saved a,f) => onReturn b child s a saved f (getPair ⟨l,r⟩)
  | z => (IndexTape.advance b z,0)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.fields_eq
