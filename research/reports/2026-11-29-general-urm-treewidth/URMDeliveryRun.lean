import URMDeliveryRelay

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
open Forest.Stream Linker URMTreewidth
open Memory.Frame (marks)
variable {m : ℕ}

structure Receipt (n m : ℕ) where
  result : Ribbon.Run n m
  work : ℕ

/-- Each channel starts on a fresh local memory tape. Neither the
producer's step count nor its guard length is passed to the session.
The port indices remain supplied. -/
def deliverAll (n : ℕ) (bs : List Bool) (s : Dense.Streams m) (k : Bus (m+1)) :
    Receipt n m :=
  let b := sendTape bs
  let t := sendTape s.tape
  let i := sendTape s.input
  let q := sendBus s.force
  let d := sendBus s.permit
  let u := sendBus k
  ⟨Ribbon.session n b.1 t.1 i.1 q.1 d.1 u.1,b.2+t.2+i.2+q.2+d.2+u.2⟩

def deliveryFee (B : ℕ) (s : Dense.Streams m) :=
  tapeFee B + tapeFee s.tape.length + tapeFee s.input.length +
    busFee m + busFee m + busFee (m+1)

theorem deliverAll_eq (n : ℕ) (bs : List Bool) (s : Dense.Streams m) (k : Bus (m+1)) :
    deliverAll n bs s k =
      ⟨Ribbon.session n bs s.tape s.input s.force s.permit k,deliveryFee bs.length s⟩ := by
  simp only [deliverAll,sendTape_eq,sendBus_eq,deliveryFee]

/-- Start at the bit reader with its supplied dimensions, unary
precision word and selector. The extra work here covers delivery. -/
def receive (t B N q m : ℕ) (xs bs : List Bool) (k : Bus (m+1)) :=
  let p := (Handoff.readInput t B N q m xs).1.previous.result
  deliverAll (Nat.log 2 m+1+B) bs p.program.value k

variable {V : Type} [LinearOrder V] [Fintype V]

theorem receive_named (t B : ℕ) (td : NiceTD V) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1)) :
    let m := td.introEdges.card
    let n := Nat.log 2 m+1+B
    let s := (Handoff.named t B td a Q D).1.previous.result.program.value
    receive t B td.nodeCount (Fintype.card V) m (Allocation.namedInput B td a Q D) (marks B) k =
      ⟨Ribbon.session n (marks B) s.tape s.input s.force s.permit k,deliveryFee B s⟩ := by
  simp only [receive,Handoff.named,deliverAll_eq,marks,List.length_replicate]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.deliverAll_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Delivery.receive_named
