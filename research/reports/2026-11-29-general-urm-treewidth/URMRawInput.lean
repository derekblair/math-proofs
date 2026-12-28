import URMRawSession
import URMDeliveryUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
variable {m : ℕ}

open Linker Forest.Stream URMTreewidth

/-- Take the readback directly as a word. Keep both endpoint
charges, including the destination pass in the earlier budget. -/
def sendWord {d : ℕ} (x : Bus d) : List Bool × ℕ :=
  let w := emit [] (List.ofFn x)
  let z := Delivery.sendTape w.1
  (z.1,z.2+4*w.2)

theorem sendWord_eq {d : ℕ} (x : Bus d) :
    sendWord x = (List.ofFn x,Delivery.busFee d) := by
  simp only [sendWord,emit_spec,List.append_nil,List.length_ofFn,Delivery.sendTape_eq,
    Delivery.busFee]

structure Receipt where
  answer : Answer
  transfer : ℕ

/-- The request is already a bit word. Program and input come
from the named producer. None of its numeric size fields are
passed on to the evaluator. -/
def deliver (bs : List Bool) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request) : Receipt :=
  let b := Delivery.sendTape bs
  let t := Delivery.sendTape s.tape
  let i := Delivery.sendTape s.input
  let q := sendWord s.force
  let d := sendWord s.permit
  let u := sendWord k
  ⟨runBits b.1 t.1 i.1 q.1 d.1 u.1 a,b.2+t.2+i.2+q.2+d.2+u.2⟩

theorem deliver_eq (bs : List Bool) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request) :
    deliver bs s k a =
      ⟨runBits bs s.tape s.input (List.ofFn s.force) (List.ofFn s.permit)
        (List.ofFn k) a,Delivery.deliveryFee bs.length s⟩ := by
  simp only [deliver,sendWord_eq,Delivery.sendTape_eq,Delivery.deliveryFee]

def receiveBits (t B N q m : ℕ) (xs bs : List Bool) (k : Bus (m+1)) (a : Request) :=
  let s := (Handoff.readInput t B N q m xs).1.previous.result.program.value
  deliver bs s k a

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem receive_eq (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    let m := td.introEdges.card
    let n := Nat.log 2 m+1+B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let x := p.program.value
    receiveBits t B td.nodeCount (Fintype.card V) m
        (Allocation.namedInput B td a Q D) (marks B) k (request v) =
      ⟨Raw.view (Pulse.session n p.guard x k) v (Ribbon.price B n p.guard x),
        Delivery.deliveryFee B x⟩ := by
  intro m n p x
  change deliver (marks B) x k (request v) = _
  rw [deliver_eq,Extent.marks_length]
  exact congrArg (fun y => Receipt.mk y (Delivery.deliveryFee B x)) (run_named valid B a Q D k v)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.sendWord_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.deliver_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.receive_eq
