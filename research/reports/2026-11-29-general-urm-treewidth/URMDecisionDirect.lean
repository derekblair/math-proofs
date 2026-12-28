import URMDirectBudget
import URMDecisionSweep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Linker
open Forest.Stream.Spool
variable {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V} {G : SimpleGraph V}

/-- Include three more copies of the frame account. This pays for
actually executing the edge/drop scans and raw stack operations,
as well as both moves of the left table,
even with the previous allowances retained. -/
def directCharge (t B : ℕ) (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  admissionWork t B td a Q D + 3*Memory.Frame.price t B td a Q D

theorem direct_le (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) :
    directCharge t B td a Q D ≤ 398 * earlier t B td a Q D selector v := by
  have prev := admission_le valid B a Q D selector v
  have room : Memory.Frame.price t B td a Q D ≤ earlier t B td a Q D selector v := by
    unfold earlier
    omega
  unfold directCharge
  omega

/-- The actual writer and the frame charge both occur in earlier.
The equality includes the linked program, guard, tail and writer cost. -/
theorem direct_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (f : List Bool) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let z := Direct.run t B td.nodeCount (Fintype.card V) m (Direct.prefixed t xs f)
    z.1 = (Handoff.named t B td a Q D).1.previous.result ∧
      z.1.work + z.2 ≤ earlier t B td a Q D selector v + directCharge t B td a Q D := by
  intro m xs z
  have same : z.1 = (Handoff.named t B td a Q D).1.previous.result := by
    unfold z
    rw [Direct.run_eq,Handoff.named_eq,Fused.named_eq,Attach.named_eq,IndexTape.named_previous,
      (OperandTape.named_spec valid B a Q D).1] <;> rfl
  have room : z.1.work + Memory.Frame.price t B td a Q D ≤ earlier t B td a Q D selector v := by
    rw [same]
    unfold earlier Pulse.preparation
    omega
  have charge : z.2 ≤ 4*Memory.Frame.price t B td a Q D +
      admissionWork t B td a Q D := by
    let u := Forest.decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
    have h := Direct.funded (Direct.parameter t) m u
    have waits := Direct.delay_le m u
    unfold z
    rw [Direct.run_eq]
    unfold Memory.Frame.price admissionWork
    unfold u m xs at h waits
    unfold m xs
    omega
  exact ⟨same,by unfold directCharge; omega⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.direct_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.direct_named
