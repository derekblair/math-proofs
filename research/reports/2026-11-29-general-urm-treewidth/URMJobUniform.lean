import URMJobInput
import URMOperandUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
open URMTreewidth OperandTape Dense Linker Linker.Allocation.Growth
theorem ceiling_mono {k j t L : ℕ} (le : k ≤ j) (h : 2 ≤ L) :
    ceiling k t L ≤ ceiling j t L := by
  have pos : 0 < L := by omega
  unfold ceiling
  exact Nat.mul_le_mul (Nat.pow_le_pow_right pos le)
    (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right le 270))))

theorem include_jobs {u v k j t L : ℕ} (h : 2 ≤ L)
    (a : u ≤ ceiling k t L) (b : v ≤ ceiling j t L) :
    u+v ≤ ceiling (max k j+5) t L := by
  have x := a.trans (ceiling_mono (le_max_left k j) h)
  have y := b.trans (ceiling_mono (le_max_right k j) h)
  apply le_trans _ (Spool.amplify (max k j) t L h)
  omega

/-- The ledger now includes the stack delivery and execution of
each local payload and task pair. The calls to placeBits still
need physical table access. -/
theorem uniform_jobs :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let d := named t B td a Q D
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walk n d.result.guard d.result.program.value selector
      let paid := x.gates + x.traffic + x.control
      let extra := jobs t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, extra + (d.result.work + (d.work + (paid + (p.visits +
        Allocation.cost x.value (z.unrank i))))) ≤ upper) ∧
      (∀ M, extra + (d.result.work + (d.work + (paid + (p.visits +
        Allocation.cost x.value (z.rank M))))) ≤ upper) := by
  obtain ⟨k,h⟩ := multiplier_poly.times nodesPoly.once
  obtain ⟨j,old⟩ := uniform_tape
  refine ⟨max k j+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := old valid B a Q D selector
  have room := (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  have cost := (jobs_bound valid B a Q D).trans room
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  exact ⟨fun i => include_jobs two cost (lo i),fun M => include_jobs two cost (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.ceiling_mono
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.include_jobs
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.JobTape.uniform_jobs
