import URMDispatchTotal
import URMCounterInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
open URMTreewidth Dense Linker Linker.Allocation.Growth Stream

/-- Add the serial traffic for the table registers once, including
the description, the probes and the three writer reservations. -/
theorem uniform_counters :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let a₀ := Handoff.named t B td a Q D
      let r := a₀.1
      let d := r.previous
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walk n d.result.guard d.result.program.value selector
      let paid := x.gates + x.traffic + x.control
      let added := Handoff.surcharge t B td a Q D + Fused.price t B td a Q D
      let access := r.tables+r.terminal
      let paths := surcharge t B td a Q D + Dispatch.price t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, paths + (added + (a₀.2 + (access + (r.jobs + (d.result.work + (d.work + (paid +
        (p.visits + Allocation.cost x.value (z.unrank i))))))))) ≤ upper) ∧
      (∀ M, paths + (added + (a₀.2 + (access + (r.jobs + (d.result.work + (d.work + (paid +
        (p.visits + Allocation.cost x.value (z.rank M))))))))) ≤ upper) := by
  obtain ⟨k,old⟩ := Dispatch.uniform_dispatch
  refine ⟨k+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := old valid B a Q D selector
  have charge := surcharge_le valid B a Q D
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  have room := Spool.amplify k t _ two
  constructor
  · intro i
    have bound := lo i
    apply le_trans _ room
    omega
  · intro M
    have bound := hi M
    apply le_trans _ room
    omega

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.CounterTape.uniform_counters
