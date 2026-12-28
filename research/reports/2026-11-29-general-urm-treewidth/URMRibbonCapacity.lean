import URMRibbonBoundary

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
open Routing
open Memory.Frame (marks)

theorem stack_fits (n m j l : ℕ) :
    j*cellBits n m ≤ codeBits n m (j+l) := by
  have h : j ≤ 2*(j+l) := by omega
  have e := Nat.mul_le_mul h (Nat.le_add_right (cellBits n m) m)
  rw [codeBits_eq]
  omega

theorem capacity (n m j l : ℕ) (t b : List Bool)
    (tc : t.length = tapeBits n m (j+l)) (bc : b.length = bankSize n m) :
    space (marks l) (marks (bankSize n m)) (startBlocks n m (kit n m j) t b) ≤
      4*t.length+2*b.length := by
  have h := stack_fits n m j l
  have c := cell_ge n m
  rw [boundary_size]
  unfold tapeBits pinBits at tc
  omega

/-- Any pause of the actual recovered execution on a full bank
has both a bounded state and an exact continuation. -/
theorem recovered_space (n m j l : ℕ) (t b : List Bool)
    (tc : t.length = tapeBits n m (j+l)) (bc : b.length = bankSize n m) :
    let x := Extent.recover (marks n) (marks m) t
    let u := startBlocks n m (kit n m j) t b
    let k := { (kit n m 0) with steps := x.steps}
    space (marks l) (marks (bankSize n m)) u ≤ 4*t.length+2*b.length ∧
      play n m k x.code b = finish n m (runBlocks n m (marks l) u) := by
  refine ⟨capacity n m j l t b tc bc,?_⟩
  have same : ({ (kit n m 0) with steps := marks (j+l)} : Kit) = kit n m (j+l) := rfl
  simp only [Extent.recover_eq t tc,same,play,resume n m j l]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.stack_fits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.capacity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.recovered_space
