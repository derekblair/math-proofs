import URMWidthBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
open URMTreewidth Dense Linker Linker.Allocation.Growth Stream

/-- Reserve two newly generated words at each read. This includes
the full serial counter and dispatch allowances in each direction. -/
theorem uniform_width :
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
      let paths := CounterTape.surcharge t B td a Q D + Dispatch.price t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, price t B td a Q D + (paths + (added + (a₀.2 + (access + (r.jobs + (d.result.work + (d.work + (paid +
        (p.visits + Allocation.cost x.value (z.unrank i)))))))))) ≤ upper) ∧
      (∀ M, price t B td a Q D + (paths + (added + (a₀.2 + (access + (r.jobs + (d.result.work + (d.work + (paid +
        (p.visits + Allocation.cost x.value (z.rank M)))))))))) ≤ upper) := by
  obtain ⟨k,h⟩ := limit_measured
  obtain ⟨j,old⟩ := CounterTape.uniform_counters
  refine ⟨max k j+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := old valid B a Q D selector
  have room := (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  have paid := (price_le valid B a Q D).trans room
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  exact ⟨fun i => JobTape.include_jobs two paid (lo i),
    fun M => JobTape.include_jobs two paid (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.TableTape.WidthBank.uniform_width
