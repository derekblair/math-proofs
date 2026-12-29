import URMDecisionFront

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open URMTreewidth Forest Forest.Stream Dense Linker Linker.Allocation.Growth

/-- Retain all earlier observations and all new ones, including
the split even though the allocator reuses its source. Each of
four observations can count the original free side. -/
theorem front_space {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) (k : Bus (td.introEdges.card+1))
    (v : Question td.introEdges.card) (d : ℕ) :
    let m := td.introEdges.card
    let xs := Allocation.namedInput B td a Q D
    let q := Fintype.card V
    let cap := ceiling d t (xs.length+B+2)
    earlier t B td a Q D k v ≤ cap →
    xs.length+CodeGen.Roster.Resident.reserve (t+1) td.nodeCount 0 ≤ cap →
    Allocation.Preorder.files (t+1) (vertexLog V+1) td.nodeCount ≤ cap →
    ∀ (f g : List Bool) (c : Tree (t+1)) (i h l j u w : ℕ)
      (p : Spool.Direct.Front.Pause), Allocation.overheadCost t td + (t+1) +
      combinedSpace t B td.nodeCount q m xs (f.drop (t+1)) c i h l j u w +
      Spool.Direct.Front.sample t td.nodeCount q xs f g p ≤
      ceiling (d+10) t (xs.length+B+2)+4*f.length+g.length := by
  intro m xs q cap old space files f g c i h l j u w p
  have slots : t+1 ≤ cap := by unfold CodeGen.Roster.Resident.reserve at space; omega
  have prev := combined_base valid B a Q D k v d old space (f.drop (t+1)) c i h l j u w
  have front := Spool.Direct.Front.sample_le valid B a Q D f g p
  have room := ten_degrees d t (xs.length+B+2) (by omega)
  have vertices := dimensions_le B td a Q D
  have alloc := (allocation_le valid B a Q D k v).trans old
  have shorter : (f.drop (t+1)).length ≤ f.length := by simp
  dsimp only [cap,xs,m,q] at *
  omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.front_space
