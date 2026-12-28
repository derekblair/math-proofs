import URMDecisionCost

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

open Linker Forest.Stream URMTreewidth
variable {m : ℕ}

/-- Each transfer and each solve is evaluated once. No typed
width enters the decision machine after the six transfers. -/
def transport (bs : List Bool) (s : Dense.Streams m) (k : Bus (m+1)) (a : Request) : Account :=
  let b := Delivery.sendTape bs
  let t := Delivery.sendTape s.tape
  let i := Delivery.sendTape s.input
  let q := sendWord s.force
  let d := sendWord s.permit
  let u := sendWord k
  let z := run b.1 t.1 i.1 q.1 d.1 u.1 a
  ⟨⟨z.1.1,b.2+t.2+i.2+q.2+d.2+u.2⟩,z.1.2,z.2⟩

theorem transport_eq (B g : ℕ) (s : Dense.Streams m) (k : Bus (m+1)) (a : Question m)
    (input : s.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : s.tape.length = tapeBits (Nat.log 2 m+1+B) m s.steps) :
    let y := Storage.deliver (marks B) s k (request a)
    transport (marks B) s k (request a) = ⟨y.1,y.2,quoteWork g s a⟩ := by
  simp only [transport,Storage.deliver,sendWord_eq,Delivery.sendTape_eq,run_eq B g s k a input code]

def receive (t B N q m : ℕ) (xs bs : List Bool) (k : Bus (m+1)) (a : Request) : Account :=
  let s := (Handoff.readInput t B N q m xs).1.previous.result.program.value
  transport bs s k a

variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

theorem receive_eq (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    let m := td.introEdges.card
    let p := (Handoff.named t B td a Q D).1.previous.result
    let y := Storage.receiveBits t B td.nodeCount (Fintype.card V) m
      (Allocation.namedInput B td a Q D) (marks B) k (request v)
    receive t B td.nodeCount (Fintype.card V) m
      (Allocation.namedInput B td a Q D) (marks B) k (request v) =
      ⟨y.1,y.2,quoteWork p.guard p.program.value v⟩ := by
  let p := (Handoff.named t B td a Q D).1.previous.result
  exact transport_eq B p.guard p.program.value k v (input_size valid B a Q D)
    (Extent.named_length valid B a Q D)

theorem receive_spec (valid : td.RootValid G t) (B : ℕ)
    (a : Input V) (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    let m := td.introEdges.card
    let n := Nat.log 2 m+1+B
    let p := (Handoff.named t B td a Q D).1.previous.result
    let s := p.program.value
    let z := receive t B td.nodeCount (Fintype.card V) m
      (Allocation.namedInput B td a Q D) (marks B) k (request v)
    z.receipt = ⟨Raw.view (Pulse.session n p.guard s k) v (Ribbon.price B n p.guard s),
      Delivery.deliveryFee B s⟩ ∧ within z (Ribbon.price B n p.guard s) := by
  intro m n p s z
  obtain ⟨ans,bill⟩ := Storage.receive_spec valid B a Q D k v
  have same := ans.trans (Raw.receive_eq valid B a Q D k v)
  rw [same] at bill
  unfold z
  rw [receive_eq valid B a Q D k v]
  exact ⟨same,bill,quote_le B n p.guard s v⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.transport_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.receive_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.receive_spec
