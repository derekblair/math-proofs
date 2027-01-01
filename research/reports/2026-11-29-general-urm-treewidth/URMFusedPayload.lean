import URMTableRawFetch
import URMFusedBank
import URMFusedSink

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open KeyBits KeyBits.Canon TableTape Linker.Template Sequential
variable {b : ℕ}

/-- Share the direct controller with raw collection. The row sink
uses only the selected ports. The dispatch ledger counts the path. -/
def fetchRow (b : ℕ) (xs : List Bool) : Raw.Meter (Readout (Payload b)) :=
  (Raw.routeRow b xs).1

theorem fetchRow_eq (b : ℕ) (xs : List Bool) : fetchRow b xs = Raw.fetch b xs := rfl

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
