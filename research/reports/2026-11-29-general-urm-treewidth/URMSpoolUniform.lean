import URMSpoolInput
import URMForestUniform

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
open URMTreewidth Dense Linker Linker.Allocation.Growth

/-- Absorb a constant multiple of the entire previous allowance.
Five powers of the input factor alone suffice. -/
theorem amplify (k t L : ℕ) (h : 2 ≤ L) :
    21*ceiling k t L + 5 ≤ ceiling (k+5) t L := by
  let e := (k+270)*(t+1)*(Nat.log 2 (t+2)+1)
  have pos : 0 < L := by omega
  have large : 0 < ceiling k t L := by unfold ceiling; positivity
  have scalar : 32 ≤ L^5 := Nat.pow_le_pow_left h 5
  have exp : e ≤ (k+5+270)*(t+1)*(Nat.log 2 (t+2)+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  calc
    _ ≤ 32*ceiling k t L := by omega
    _ = (L^k * 32)*2^e := by
      change 32*(L^k * 2^e) = _
      rw [← mul_assoc,mul_comm 32]
    _ ≤ ceiling (k+5) t L := by
      rw [ceiling,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ scalar)
        (Nat.pow_le_pow_right (by decide : 0 < 2) exp)

theorem include_work {m k t L : ℕ} {α : Type} {x : Allocation.Run m}
    {d : Linked m} {z : Sequential.Measured α} {s p : ℕ}
    (h : Agrees d x.result) (two : 2 ≤ L)
    (le : s + (p + (x.result.value.visits + Allocation.cost x z)) ≤ ceiling k t L) :
    d.work + (s + (p + (x.result.value.visits + Allocation.cost x z))) ≤
      ceiling (k+5) t L := by
  have charge := h.2.2.2
  apply le_trans _ (amplify k t L two)
  unfold Allocation.cost Producer.walkBill Producer.initialCost at le ⊢
  omega

/-- The old ledger is an upper allowance for the unchanged components.
Keep even the earlier write charges when adding all the stack work.
Both walks use the program obtained from the released archive. -/
theorem uniform_spooled :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (selector : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let d := fromNamed t B td a Q D
      let x := framedPrepare t B td a Q D
      let p := x.value.result.value
      let z := walk n d.guard d.program.value selector
      let paid := x.gates + x.traffic + x.control
      let saved := savedPrepare t B td a Q D
      let upper := ceiling k t ((Allocation.namedInput B td a Q D).length+B+2)
      (∀ i, d.work + (saved + (paid + (p.visits + Allocation.cost x.value (z.unrank i)))) ≤ upper) ∧
      (∀ M, d.work + (saved + (paid + (p.visits + Allocation.cost x.value (z.rank M)))) ≤ upper) := by
  obtain ⟨k,h⟩ := uniform_metered
  refine ⟨k+5,?_⟩
  intro V ord fin t td G valid B a Q D selector
  obtain ⟨lo,hi⟩ := h valid B a Q D selector
  have ok := fromNamed_spec valid B a Q D
  have two : 2 ≤ (Allocation.namedInput B td a Q D).length+B+2 := by omega
  simp only [ok.1,ok.2.1]
  exact ⟨fun i => include_work ok two (lo i),fun M => include_work ok two (hi M)⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.amplify
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.include_work
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.Stream.Spool.uniform_spooled
