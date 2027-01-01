import URMFusedInput
import URMAttachUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
open URMTreewidth Dense Linker Linker.Allocation.Growth

/-- Preparation uses the action groups once. Both indexing
directions use the resulting program, with the same exponent. -/
theorem uniform_fused :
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
      let access := r.tables+r.terminal
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, a₀.2 + (access + (r.jobs + (d.result.work + (d.work + (paid + (p.visits +
        Allocation.cost x.value (z.unrank i))))))) ≤ upper) ∧
      (∀ M, a₀.2 + (access + (r.jobs + (d.result.work + (d.work + (paid + (p.visits +
        Allocation.cost x.value (z.rank M))))))) ≤ upper) := by
  simpa only [named_eq] using Attach.uniform_attach

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Fused.uniform_fused
