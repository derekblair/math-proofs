import URMDispatchBudget
import URMHandoffTotal

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
open URMTreewidth Dense Linker Linker.Allocation.Growth Stream
open Stream.Handoff (named surcharge)

theorem limit_measured : MeasuredCost (fun p => limit p.b p.N) := by
  have bound := ((Allocation.Growth.fixed 7).times slotsPoly).add (Allocation.Growth.fixed 1)
  have size := (Allocation.Growth.fixed 2).times bound
  have sitesBound := (Allocation.Growth.fixed 2).times (size.times (size.times (Allocation.Growth.fixed 2)))
  have d := bound.log.add (Allocation.Growth.fixed 1)
  have row := ((Allocation.Growth.fixed 5).times slotsPoly).add (((Allocation.Growth.fixed 10).times slotsPoly).times d)
  have visit := ((Allocation.Growth.fixed 36).times d).add ((Allocation.Growth.fixed 10).times row)
  exact sitesBound.lift.add (nodesPoly.times visit).once

/-- The controllers and reader ports are paid once on the
description path. Both walks use the resulting guard and program. -/
theorem uniform_dispatch :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let a₀ := named t B td a Q D
      let r := a₀.1
      let d := r.previous
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walk n d.result.guard d.result.program.value selector
      let paid := x.gates + x.traffic + x.control
      let added := surcharge t B td a Q D + Fused.price t B td a Q D
      let access := r.tables+r.terminal
      let paths := price t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, paths + (added + (a₀.2 + (access + (r.jobs + (d.result.work + (d.work + (paid +
        (p.visits + Allocation.cost x.value (z.unrank i))))))))) ≤ upper) ∧
      (∀ M, paths + (added + (a₀.2 + (access + (r.jobs + (d.result.work + (d.work + (paid +
        (p.visits + Allocation.cost x.value (z.rank M))))))))) ≤ upper) := by
  obtain ⟨k,h⟩ := limit_measured
  obtain ⟨j,old⟩ := Handoff.uniform_handoff
  refine ⟨max k j+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := old valid B a Q D selector
  have room := (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  have paid := (price_le valid B a Q D).trans room
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  exact ⟨fun i => JobTape.include_jobs two paid (lo i),
    fun M => JobTape.include_jobs two paid (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.limit_measured
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.Dispatch.uniform_dispatch
