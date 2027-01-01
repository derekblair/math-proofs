import URMDirectBudget
import URMDecisionSweep
import URMSieveRun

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

/-- Read all the scalar charges from this invocation of the linker.
The writer is part of the previous result. -/
def linkedFees {m : ℕ} (y : IndexTape.Ready m × ℕ) :=
  y.2 + (y.1.tables+y.1.terminal) + y.1.jobs + y.1.previous.result.work + y.1.previous.work

theorem direct_meter (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (f : List Bool) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let z := Direct.production t B td.nodeCount (Fintype.card V) m (Direct.prefixed t xs f)
    let p := (Handoff.named t B td a Q D).1.previous.result
    z.1 = Handoff.named t B td a Q D ∧
      linkedFees z.1 + z.2 + Sieve.session (Nat.log 2 m+1+B) p.guard p.program.value ≤
        earlier t B td a Q D selector v + directCharge t B td a Q D := by
  intro m xs z p
  have same : z.1 = Handoff.named t B td a Q D := by
    unfold z
    rw [Direct.production_eq] <;> rfl
  have room : linkedFees z.1 + Memory.Frame.price t B td a Q D +
      Sieve.session (Nat.log 2 m+1+B) p.guard p.program.value ≤ earlier t B td a Q D selector v := by
    rw [same]
    unfold earlier Pulse.preparation linkedFees p m
    omega
  have charge : z.2 ≤ 4*Memory.Frame.price t B td a Q D +
      admissionWork t B td a Q D := by
    let u := Forest.decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) xs
    have h := Direct.funded (Direct.parameter t) m u
    have waits := Direct.delay_le m u
    unfold z
    rw [Direct.production_eq]
    unfold Memory.Frame.price admissionWork
    unfold u m xs at h waits
    unfold m xs
    omega
  exact ⟨same,by unfold directCharge; omega⟩

/-- The returned counters include the guard and the unread tail. -/
theorem direct_named (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (f : List Bool) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let z := Direct.run t B td.nodeCount (Fintype.card V) m (Direct.prefixed t xs f)
    z.1 = (Handoff.named t B td a Q D).1.previous.result ∧
      z.1.work + z.2 ≤ earlier t B td a Q D selector v + directCharge t B td a Q D := by
  intro m xs z
  obtain ⟨same,room⟩ := direct_meter valid B a Q D selector v f
  refine ⟨congrArg (fun y : IndexTape.Ready m × ℕ => y.1.previous.result) same,?_⟩
  unfold z Direct.run
  unfold linkedFees at room
  dsimp only [m,xs]
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.direct_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.direct_meter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.direct_named
