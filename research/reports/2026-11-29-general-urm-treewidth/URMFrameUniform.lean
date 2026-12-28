import URMFrameTree
import URMWidthBudget
import URMJobUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth

theorem limit_measured : MeasuredCost (fun p => limit p.b p.N) := by
  have sq := (Allocation.Growth.fixed 64).times (keyPoly.times keyPoly)
  have linear := (Allocation.Growth.fixed 224).times keyPoly
  have baseCost := (sq.add linear).add (Allocation.Growth.fixed 32)
  have renew := ((Allocation.Growth.fixed 7).times slotsPoly).add (Allocation.Growth.fixed 1)
  exact (((Allocation.Growth.fixed 7).times nodesPoly).times (baseCost.add renew)).twice

def price {V : Type} [LinearOrder V] [Fintype V] (t B : ℕ)
    (td : NiceTD V) (a : Input V) (Q D : Finset (Sym2 V)) :=
  let tree := Forest.decoded t td.nodeCount (Nat.log 2 (Fintype.card V)) (Allocation.namedInput B td a Q D)
  work td.introEdges.card tree

theorem price_le {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
    {G : SimpleGraph V} (valid : td.RootValid G t) (B : ℕ) (a : Input V)
    (Q D : Finset (Sym2 V)) :
    price t B td a Q D ≤ limit (t+1) td.nodeCount := by
  rw [← decoded_nodes valid B a Q D]
  exact tree_le _ _

/-- Add the generated transfers to both measured directions. The
old preparation charges are retained in full. No supplied memory
trace, space hypothesis or polynomial degree is required here. -/
theorem uniform_frames :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m + 1 + B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let added := price t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, added + (old + invoice x n p.guard p.program.value selector (Pulse.cost m)
        (downFee m) (fun z => z.unrank i)) ≤ upper) ∧
      (∀ M, added + (old + invoice x n p.guard p.program.value selector (Pulse.cost m+4*m)
        (upFee m) (fun z => z.rank M)) ≤ upper) := by
  obtain ⟨k,h⟩ := limit_measured
  obtain ⟨j,old⟩ := uniform_serial
  refine ⟨max k j+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := old valid B a Q D selector
  have room := (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  have paid := (price_le valid B a Q D).trans room
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  exact ⟨fun i => JobTape.include_jobs two paid (lo i),
    fun M => JobTape.include_jobs two paid (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.limit_measured
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.price_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Memory.Frame.uniform_frames
