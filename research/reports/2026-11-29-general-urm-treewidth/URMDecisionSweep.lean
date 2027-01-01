import URMAlignSpool
import URMReloadSweep
import URMPeakGrowth
import URMDecisionAdmission

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.CodeGen.Roster Linker Linker.Producer Linker.Allocation.Growth

/-- Observations on the supplied tables. The prefix and the same
tails occur in the execution and the storage estimate. The caller
chooses a sink, whose internal work and space are separate. -/
def tableSweep (k : ℕ) {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ) (td : NiceTD V)
    (a : Input V) (Q D : Finset (Sym2 V)) : Prop :=
  let m := td.introEdges.card
  let xs := Allocation.namedInput B td a Q D
  let d := Nat.log 2 (Fintype.card V)
  let u := Forest.decoded t td.nodeCount d xs
  ∀ {α : Type} (c : Align.Sink α) (f : List Bool) (tape tail : Tree (t+1) → List Bool),
    (∀ y, tape y = TableTape.pack (keys m y) ++ tail y) → ∀ z,
    Reload.execute t td.nodeCount d c tape ⟨KeyBits.tag t xs,f⟩ z =
      some (⟨xs,(KeyBits.tag t []).reverse ++ f⟩,
        Slots.synced (t+1) (Align.expected m c u z) (scheduledWork t B td a Q D)) ∧
    ∀ r, (∀ y, (tail y).length ≤ r) → ∀ i j l,
      Resident.sample t xs f tape u i j l ≤
        xs.length+f.length+Resident.reserve (t+1) td.nodeCount r ∧
      Resident.sample t xs f tape u i j l ≤
        ceiling k t (xs.length+B+2)+f.length+(td.nodeCount+2)*r

theorem tableSweep_spec {k : ℕ} {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V))
    (h : (Allocation.namedInput B td a Q D).length+Resident.reserve (t+1) td.nodeCount 0 ≤
      ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)) :
    tableSweep k t B td a Q D := by
  unfold tableSweep
  intro m xs d u α c f tape tail packed z
  refine ⟨(Reload.execute_eq _ _ _ _ _ _ _).trans (Align.named t B td a Q D c f tape tail packed z),?_⟩
  intro r short i j l
  have cap : Resident.sample t xs f tape u i j l ≤
      xs.length+f.length+Resident.reserve (t+1) td.nodeCount r :=
    Resident.named_le valid B a Q D f tape tail packed r short i j l
  refine ⟨cap,?_⟩
  rw [Resident.reserve_eq] at cap
  change xs.length+Resident.reserve (t+1) td.nodeCount 0 ≤ ceiling k t (xs.length+B+2) at h
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.tableSweep_spec
