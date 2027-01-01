import URMOperandInput
import URMSpoolUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
open URMTreewidth Dense Linker Linker.Allocation.Growth
/-- Retain the previous writer reserve and replace the operand
charge. Its factor of two is paid on a distinct summand, so the
same exponent increase covers both changes. -/
theorem include_tape {m k t L : ℕ} {α : Type} {x : Allocation.Run m}
    {d : Spool.Linked m} {z : Sequential.Measured α} {s p u : ℕ}
    (h : Spool.Agrees d x.result) (extra : u ≤ 2*s) (two : 2 ≤ L)
    (le : s + (p + (x.result.value.visits + Allocation.cost x z)) ≤ ceiling k t L) :
    d.work + (u + (p + (x.result.value.visits + Allocation.cost x z))) ≤
      ceiling (k+5) t L := by
  have writer := h.2.2.2
  apply le_trans _ (Spool.amplify k t L two)
  unfold Allocation.cost Producer.walkBill Producer.initialCost at le ⊢
  omega

theorem uniform_tape :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let d := named t B td a Q D
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walk n d.result.guard d.result.program.value selector
      let paid := x.gates + x.traffic + x.control
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, d.result.work + (d.work + (paid + (p.visits + Allocation.cost x.value (z.unrank i)))) ≤ upper) ∧
      (∀ M, d.result.work + (d.work + (paid + (p.visits + Allocation.cost x.value (z.rank M)))) ≤ upper) := by
  obtain ⟨k,h⟩ := uniform_metered
  refine ⟨k+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  obtain ⟨result,extra⟩ := named_spec valid B a Q D
  have ok := Spool.fromNamed_spec valid B a Q D
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  simp only [result,ok.1,ok.2.1]
  exact ⟨fun i => include_tape ok extra two (lo i),fun M => include_tape ok extra two (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.include_tape
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.OperandTape.uniform_tape
