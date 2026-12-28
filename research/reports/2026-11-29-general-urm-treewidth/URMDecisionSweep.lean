import URMAlignSpool
import URMPeakNamed
import URMDecisionAdmission

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.CodeGen.Roster Linker Linker.Producer

/-- Observations on the supplied tables. The prefix and the same
tails occur in the execution and the storage estimate. The caller
chooses a sink, whose internal work and space are separate. -/
def tableSweep {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) : Prop :=
  let m := td.introEdges.card
  let xs := Allocation.namedInput B td a Q D
  let d := Nat.log 2 (Fintype.card V)
  let u := Forest.decoded t td.nodeCount d xs
  ∀ {α : Type} (c : Align.Sink α) (f : List Bool) (tape tail : Tree (t+1) → List Bool),
    (∀ y, tape y = TableTape.pack (keys m y) ++ tail y) → ∀ z,
    Align.execute t td.nodeCount d c tape ⟨KeyBits.tag t xs,f⟩ z =
      some (⟨xs,(KeyBits.tag t []).reverse ++ f⟩,
        Slots.synced (t+1) (Align.expected m c u z) (scheduledWork t B td a Q D)) ∧
    ∀ r, (∀ y, (tail y).length ≤ r) → ∀ i j k,
      Resident.sample t xs f tape u i j k ≤
        xs.length+f.length+Resident.reserve (t+1) td.nodeCount r

theorem tableSweep_spec {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) : tableSweep t B td a Q D := by
  unfold tableSweep
  intro m xs d u α c f tape tail packed z
  exact ⟨Align.named t B td a Q D c f tape tail packed z,
    fun r short i j k => Resident.named_le valid B a Q D f tape tail packed r short i j k⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tableSweep_spec
