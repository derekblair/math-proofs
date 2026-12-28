import URMFusedPorts
import URMFusedBank
import URMFusedSink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open KeyBits KeyBits.Canon TableTape Linker.Template Sequential
variable {b : ℕ}

def fetchRow (b : ℕ) (xs : List Bool) : Raw.Meter (Readout (Payload b)) :=
  let d := Forest.depth b
  let h := probeWidth b
  let a := Raw.unary Raw.increment (digits d 0) xs
  let z := Raw.unary (Raw.extend (digits h (1+3*d))) (digits d 0,digits h (b*(2+d))) a.value.rest
  let u := number d a.value.value
  let v := number d z.value.value.1
  let t := tap (rowWidth b u v) z.value.value.2 z.value.rest
  ⟨⟨⟨u,v,t.value.value⟩,t.value.rest,a.value.reads+(z.value.reads+t.value.reads)⟩,
    a.gates+z.gates+t.gates,t.tests⟩

theorem fetchRow_eq (b : ℕ) (xs : List Bool) : fetchRow b xs = Raw.fetch b xs := by
  simp only [fetchRow,tap_eq,Raw.fetch,Raw.decodePayload]

theorem fetchRow_field (p : Payload b) (hu : p.privateCount ≤ 3*b)
    (hv : p.edgeCount ≤ 3*b) (tail : List Bool) :
    fetchRow b ((payloadField b).write p ++ tail) =
      ⟨⟨p,tail,((payloadField b).write p).length⟩,Frames.gates p,Frames.carries p⟩ := by
  rw [fetchRow_eq]
  exact Frames.fetch_payload p hu hv tail

/-- The key writer now sees the port vector from the countdown.
The earlier indexed buffer occurs only in the agreement proof. -/
def rowSink (b : ℕ) :
    Sink (Marks.Head.direct (Marks.payloadReader b) (fun _ => rfl)) JobTape.Bank where
  send := keyStep
  run p l r s :=
    let a := fetchRow b s
    let t := tagChecks a.value.value+a.tests
    ⟨⟨⟨keyStep p a.value.value,a.value.rest,a.value.reads⟩,a.gates,0,t⟩,l,r,0⟩
  agrees p l r s := by
    simp only [fetchRow_eq,Marks.Head.direct,Marks.payloadReader,update,replace]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.fetchRow_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.fetchRow_field
