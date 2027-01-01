import URMStorageWalkSession

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

open Linker Forest.Stream URMTreewidth

/-- Transfer all six words exactly once. Keep the transfer bill
separate from the storage counter inside the guard. -/
def deliver (bs : List Bool) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request) :
    Receipt × Bill :=
  let b := Delivery.sendTape bs
  let t := Delivery.sendTape s.tape
  let i := Delivery.sendTape s.input
  let q := sendWord s.force
  let d := sendWord s.permit
  let u := sendWord k
  let z := Storage.runBits b.1 t.1 i.1 q.1 d.1 u.1 a
  (⟨z.1,b.2+t.2+i.2+q.2+d.2+u.2⟩,z.2)

theorem deliver_spec (B g : ℕ) (s : Dense.Streams m) (k : Bus (m+1)) (a : Question m)
    (input : s.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : s.tape.length = tapeBits (Nat.log 2 m+1+B) m s.steps) :
    let z := Storage.deliver (marks B) s k (request a)
    z.1 = Raw.deliver (marks B) s k (request a) ∧ covered z.2 z.1.answer.paid := by
  have h := runBits_spec B g s k a input code
  simp only [Storage.deliver,Raw.deliver,sendWord_eq,Delivery.sendTape_eq]
  refine ⟨?_,h.2⟩
  rw [h.1]

def receiveBits (t B N q m : ℕ) (xs bs : List Bool) (k : Bus (m+1)) (a : Request) :=
  let s := (Handoff.readInput t B N q m xs).1.previous.result.program.value
  Storage.deliver bs s k a

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem receive_spec (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    let m := td.introEdges.card
    let z := Storage.receiveBits t B td.nodeCount (Fintype.card V) m
      (Allocation.namedInput B td a Q D) (marks B) k (request v)
    z.1 = Raw.receiveBits t B td.nodeCount (Fintype.card V) m
      (Allocation.namedInput B td a Q D) (marks B) k (request v) ∧ covered z.2 z.1.answer.paid := by
  let p := (Handoff.named t B td a Q D).1.previous.result
  exact deliver_spec B p.guard p.program.value k v
    (input_size valid B a Q D) (Extent.named_length valid B a Q D)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.deliver_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.receive_spec
