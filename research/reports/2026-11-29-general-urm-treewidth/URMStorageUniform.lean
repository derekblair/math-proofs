import URMStorageSolver

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open HeadTape (Cursor draw)
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)
open Spindle (Pack linked size cells)

open URMTreewidth Forest Forest.Stream Linker Linker.Allocation.Growth

theorem use_meter {x : Receipt × ℕ} {y : Receipt} {extra rest bound : ℕ}
    (ok : x.1 = y ∧ x.2 ≤ x.1.answer.paid)
    (h : y.transfer+(y.answer.paid+extra+rest) ≤ bound) :
    x.1.transfer+(x.2+extra+rest) ≤ bound := by
  rw [← ok.1] at h
  exact (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_right ok.2 extra) rest) x.1.transfer).trans h

/-- Substitute the storage meter once, keeping the earlier
charges for arithmetic, routing, recovery and production. -/
theorem uniform_storage :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let m := td.introEdges.card
      let n := Nat.log 2 m+1+B
      let p := (Handoff.named t B td a Q D).1.previous.result
      let x := (framedPrepare t B td a Q D).value
      let old := Pulse.preparation t B td a Q D
      let added := Memory.Frame.price t B td a Q D
      let s := p.program.value
      let clock := Extent.increment n p.guard s
      let z := fun v : Question m => Storage.receiveBits t B td.nodeCount (Fintype.card V) m
        (Allocation.namedInput B td a Q D) (marks B) selector (request v)
      let extra := additional n p.guard s
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, (z (.unrank i)).1.transfer+((z (.unrank i)).2+extra+
        (clock+(added+(old+invoice x n p.guard s selector
          (Pulse.cost m) (downFee m) (fun v => v.unrank i))))) ≤ upper) ∧
      (∀ M, (z (.rank M)).1.transfer+((z (.rank M)).2+extra+
        (clock+(added+(old+invoice x n p.guard s selector
          (Pulse.cost m+4*m) (upFee m) (fun v => v.rank M))))) ≤ upper) := by
  obtain ⟨k,h⟩ := uniform_raw
  refine ⟨k,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  intro m n p x old added s clock z extra upper
  exact ⟨fun i => use_meter (receive_spec valid B a Q D selector (.unrank i)) (lo i),
    fun M => use_meter (receive_spec valid B a Q D selector (.rank M)) (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.use_meter
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.uniform_storage
