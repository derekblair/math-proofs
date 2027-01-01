import URMGrowthInput

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
open URMTreewidth Dense Sequential

/-- One constant for the exponent of the squared attempt allowance.
The full expression before the inequality is linear in log and in b. -/
theorem exponent_bound (b : ℕ) (pos : 1 ≤ b) :
    attemptBits b + attemptBits b ≤ 270*b*(Nat.log 2 (b+1)+1) := by
  have eq : attemptBits b + attemptBits b =
      (74*b+10)*Nat.log 2 (b+1) + (236*b+34) := by
    unfold attemptBits stateBits branchBits
    ring
  rw [eq,mul_add (270*b),mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

def ceiling (k t L : ℕ) := L^k * 2^((k+270)*(t+1)*(Nat.log 2 (t+2)+1))

theorem absorb (k t L S : ℕ) (le : S ≤ L*2^(t+1)) :
    S^k * 2^(attemptBits (t+1)+attemptBits (t+1)) ≤ ceiling k t L := by
  have extra : (t+1)*k ≤ k*(t+1)*(Nat.log 2 (t+2)+1) := by
    rw [mul_comm (t+1) k]
    exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.succ_pos _)
  have exp := Nat.add_le_add extra (exponent_bound (t+1) (Nat.succ_pos _))
  have split : (k+270)*(t+1)*(Nat.log 2 (t+2)+1) =
      k*(t+1)*(Nat.log 2 (t+2)+1) + 270*(t+1)*(Nat.log 2 (t+2)+1) := by ring
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left le k)).trans
  rw [mul_pow,← pow_mul,mul_assoc,← pow_add,ceiling,split]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) exp)

/-- One polynomial degree works in both directions. This sums the
measured gates, transfers and probes with a unit per candidate visit.
The cost of implementing a visit is outside this sum. -/
theorem uniform_walks :
    ∃ k : ℕ, ∀ {V : Type} [LinearOrder V] [Fintype V] {t : ℕ} {td : NiceTD V}
      {G : SimpleGraph V}, td.RootValid G t → ∀ (B : ℕ) (a : Input V)
      (Q D : Finset (Sym2 V)) (mask : Bus (td.introEdges.card+1)),
      let n := Nat.log 2 td.introEdges.card + 1 + B
      let x := prepare t B td a Q D
      let p := x.result.value
      let z := walk n p.guard p.program.value mask
      let upper := ceiling k t ((namedInput B td a Q D).length+B+2)
      (∀ i, p.visits + cost x (z.unrank i) ≤ upper) ∧
      (∀ M, p.visits + cost x (z.rank M) ≤ upper) := by
  obtain ⟨k,h⟩ := (limitBound 9).add (limitBound 6)
  refine ⟨k,?_⟩
  intro V ord fin t td G valid B a Q D mask
  obtain ⟨visits,lo,hi⟩ := named_bounds valid B a Q D mask
  have both := (h (dims t B td)).trans (absorb k t _ _ (size_bound t B td a Q D))
  simp only [limit_eq] at both
  have down := (Nat.le_add_right _ _).trans both
  have up := (Nat.le_add_left _ _).trans both
  exact ⟨fun i => (Nat.add_le_add visits (lo i)).trans down,
    fun M => (Nat.add_le_add visits (hi M)).trans up⟩

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.exponent_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.absorb
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.uniform_walks
