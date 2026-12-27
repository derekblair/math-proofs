import URMAllocationBudget

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
/-- Keep the five input dimensions independent. In particular the
polynomial degree cannot depend on a graph, a width or a walk. -/
structure Dims where
  t : ℕ
  B : ℕ
  N : ℕ
  q : ℕ
  m : ℕ

def Dims.size (p : Dims) := p.t + (p.B+p.N+p.q+p.m+2)
def Dims.b (p : Dims) := p.t+1
def Dims.v (p : Dims) := Nat.log 2 p.q+1
def Dims.n (p : Dims) := Nat.log 2 p.m+1+p.B
def Dims.w (p : Dims) := p.v+p.v
def Dims.A (p : Dims) := attemptBits p.b
def Dims.factor (p : Dims) := 2^(p.A+p.A)

def Bound (r f : Dims → ℕ) := ∃ k : ℕ, ∀ p : Dims, f p ≤ p.size^k * r p
abbrev PolyCost := Bound (fun _ => 1)
abbrev MeasuredCost := Bound Dims.factor

variable {r f g : Dims → ℕ}

theorem size_two (p : Dims) : 2 ≤ p.size := by unfold Dims.size; omega

theorem basic (h : ∀ p : Dims, f p ≤ p.size) : PolyCost f := by
  refine ⟨1,fun p => ?_⟩
  simpa only [pow_one,mul_one] using h p

theorem fixed (c : ℕ) : PolyCost (fun _ => c) := by
  refine ⟨c,fun p => ?_⟩
  rw [mul_one]
  exact (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (size_two p) c)

theorem Bound.add (a : Bound r f) (b : Bound r g) : Bound r (fun p => f p + g p) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨max i j + 1,fun p => ?_⟩
  have pos : 0 < p.size := (by decide : 0 < 2).trans_le (size_two p)
  have left := Nat.pow_le_pow_right pos (le_max_left i j)
  have right := Nat.pow_le_pow_right pos (le_max_right i j)
  have step : p.size^i + p.size^j ≤ p.size^(max i j+1) := by
    rw [pow_succ]
    apply (Nat.add_le_add left right).trans
    rw [← mul_two]
    exact Nat.mul_le_mul_left _ (size_two p)
  apply (Nat.add_le_add (hi p) (hj p)).trans
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ step

/-- Multiplication by a polynomial preserves the same exponential
factor, including when the factor is identically one. -/
theorem Bound.times (a : Bound (fun _ => 1) f) (b : Bound r g) : Bound r (fun p => f p * g p) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨i+j,fun p => ?_⟩
  rw [pow_add,mul_assoc]
  have h : f p ≤ p.size^i := by simpa only [mul_one] using hi p
  exact Nat.mul_le_mul h (hj p)

theorem Bound.log (a : Bound (fun _ => 1) f) : PolyCost (fun p => Nat.log 2 (f p)) := by
  obtain ⟨i,hi⟩ := a
  exact ⟨i,fun p => (Nat.log_le_self 2 (f p)).trans (hi p)⟩

theorem Bound.maximum (a : Bound (fun _ => 1) f) (b : PolyCost g) :
    PolyCost (fun p => max (f p) (g p)) := by
  obtain ⟨i,hi⟩ := a.add b
  exact ⟨i,fun p => (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (hi p)⟩

theorem Bound.lift (a : Bound (fun _ => 1) f) : MeasuredCost f := by
  obtain ⟨i,hi⟩ := a
  refine ⟨i,fun p => (hi p).trans (Nat.mul_le_mul_left _ ?_)⟩
  unfold Dims.factor
  exact Nat.succ_le_of_lt (by positivity)

theorem Bound.once (a : Bound (fun _ => 1) f) : MeasuredCost (fun p => f p * 2^p.A) := by
  obtain ⟨i,hi⟩ := a
  refine ⟨i,fun p => ?_⟩
  have h : f p ≤ p.size^i := by simpa only [mul_one] using hi p
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right p.A p.A))

theorem Bound.twice (a : Bound (fun _ => 1) f) : MeasuredCost (fun p => f p * p.factor) := by
  obtain ⟨i,hi⟩ := a
  refine ⟨i,fun p => ?_⟩
  exact Nat.mul_le_mul_right _ (by simpa only [mul_one] using hi p)

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.size_two
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.basic
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.fixed
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.Bound.add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.Bound.times
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.Bound.log
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.Bound.maximum
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.Bound.lift
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.Bound.once
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Linker.Allocation.Growth.Bound.twice
