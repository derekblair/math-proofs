import URMIndexBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
open URMTreewidth Dense Linker Linker.Allocation.Growth

/-- All three counters come from the same input reader as the
guard and program. Key comparison gates remain in the old ledger. -/
theorem uniform_index :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let r := named t B td a Q D
      let d := r.previous
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walk n d.result.guard d.result.program.value selector
      let paid := x.gates + x.traffic + x.control
      let access := r.tables+r.terminal
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, access + (r.jobs + (d.result.work + (d.work + (paid + (p.visits +
        Allocation.cost x.value (z.unrank i)))))) ≤ upper) ∧
      (∀ M, access + (r.jobs + (d.result.work + (d.work + (paid + (p.visits +
        Allocation.cost x.value (z.rank M)))))) ≤ upper) := by
  obtain ⟨k,h⟩ := allowance_measured
  obtain ⟨j,old⟩ := JobTape.uniform_jobs
  refine ⟨max k j+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := old valid B a Q D selector
  have room := (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  have paid := (access_le valid B a Q D).trans room
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  simp only [named_previous,named_jobs]
  exact ⟨fun i => JobTape.include_jobs two paid (lo i),
    fun M => JobTape.include_jobs two paid (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.IndexTape.uniform_index
