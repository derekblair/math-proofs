import URMHandoffState
import URMHandoffJoin

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
open Returns Linker
open Fused (Sink Loaded)
variable {w h n m : ℕ} {α : Type} {f : Marks.Field α} {d : Marks.Head.Device f}

def fields (b : ℕ) (buf : Buffer w h n m) (s : List Bool) (a : Bill)
    (k : Sink d Loaded)
    (next : List Bool → Bill → IndexTape.Store w h n m → MachineBits w h n m) :
    Reading w h n m :=
  let u := Fused.drive (Fused.keySink b) Fused.initial [] [] s
  let x := Fused.drive k ⟨u.value.value,0⟩ [] [] u.value.rest
  through buf x.value.value (next x.value.rest (a.fields u x))

theorem fields_eq (b : ℕ) (buf : Buffer w h n m) (s : List Bool) (a : Bill)
    (k j : Sink d Loaded) (send : k.send = j.send)
    (next : List Bool → Bill → IndexTape.Store w h n m → MachineBits w h n m)
    (old : List Bool → Bill → Output (Pool w h n m) → OperandTape.Device w h n m)
    (same : ∀ tail bill z, project (next tail bill z) = old tail bill (display z)) :
    report (fields b buf s a k next) = Fused.fields b buf s a j old := by
  have eq (v : Loaded) (t : List Bool) :
      Fused.drive k v [] [] t = Fused.drive j v [] [] t := by
    rw [Fused.drive_eq,Fused.drive_eq,send]
  simp only [fields,Fused.fields,eq]
  apply through_eq
  exact same _ _

def onReturn (b : ℕ) (z : IndexTape.Store w h n m) (s : List Bool) (a : Bill)
    (saved : Saved) (free : List Bool) : Option (Bool × Bool × Head) → Reading w h n m
  | some (false,false,p) =>
    ((((.done z s p.live p.free saved (a.pay 0 0 4 2),free),0),0),0)
  | some (false,true,p) =>
    fields b z.buf s (a.pay 0 0 4 2) (single w h n m z.bits) fun rest bill out =>
      (.up (prior z.gates out) rest p.live p.free saved bill,free)
  | some (true,false,p) =>
    let q := putPair true true p
    let t := save w h n m z.bits ⟨saved.bits,free⟩
    ((((.down z.buf s q.live q.free ⟨t.1.live,z.gates::saved.counts⟩
      ((a.pay 0 0 8 2).charge t.2),t.1.free),0),0),0)
  | some (true,true,p) =>
    let y := recover w h n m saved.bits free [] 0
    fields b z.buf s (a.pay 0 0 4 2) (pair w h n m y.bits z.bits) fun rest bill out =>
      (.up (prior (saved.counts.headD 0+z.gates) out) rest p.live p.free
        ⟨y.pos.live,saved.counts.tail⟩ (bill.charge y.cost),y.pos.free)
  | none => ((((.invalid,free),0),0),0)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Handoff.fields_eq
