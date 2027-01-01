import HasseCopyCursor

/-! Count the bits on changing private stacks at every instruction of
the first width copy, including the two unsuccessful pops. The reference
sum reads the original log, including the complete header offset. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

def copyReading (I : Input) (f : List Bool → List Bool → List Bool → ℕ) (j : ℕ) : ℕ :=
  match (pairedLog I)[recordBoundary I.n+j]? with
  | none => 0
  | some e => f (e.1.stk (lag .pw)) (e.1.stk (lag .qw)) (e.1.stk (lag .t1))

/-- Pair the two loop tests at the same local index. The second
test runs W+1 instructions after the first. -/
theorem copy_readings (I : Input) (h : (Exec.core I).length = 0)
    (f : List Bool → List Bool → List Bool → ℕ) (i : ℕ)
    (hi : i ≤ Reader.pairWidth 0 I.n) :
    let W := Reader.pairWidth 0 I.n
    copyReading I f i = f (unary (W-i)) (unary i) (unary i) ∧
    copyReading I f (W+1+i) = f (unary i) (unary W) (unary (W-i)) := by
  let W := Reader.pairWidth 0 I.n
  constructor
  · rw [copyReading, copy_edge I h i (by omega)]
    dsimp only [copyPoint]
    rw [ite_eq_left hi]
    change f (Packed.expand (Packed.block true (W-i))) (Packed.expand (Packed.block true i))
      (Packed.expand (Packed.block true i)) = _
    rewrite [Packed.expand_block, Packed.expand_block]; rfl
  · rw [copyReading, copy_edge I h (W+1+i) (by omega)]
    dsimp only [copyPoint]
    rw [ite_eq_right (show ¬ W+1+i ≤ W by omega), Nat.add_sub_cancel_left]
    change f (Packed.expand (Packed.block true i)) (Packed.expand (Packed.block true W))
      (Packed.expand (Packed.block true (W-i))) = _
    rewrite [Packed.expand_block, Packed.expand_block, Packed.expand_block]; rfl

def copyCharge (p q t : ℕ) (a b c : List Bool) := p*a.length + q*b.length + t*c.length

private theorem paired_charge (W i p q t : ℕ) (hi : i ≤ W) :
    copyCharge p q t (unary (W-i)) (unary i) (unary i) +
      copyCharge p q t (unary i) (unary W) (unary (W-i)) = (p+q+t)*W + q*i := by
  simp only [copyCharge, length_unary]
  calc
    _ = (p+t)*(W-i+i) + q*W + q*i := by ring
    _ = _ := by rw [Nat.sub_add_cancel hi]; ring

private theorem twice_sum (W : ℕ) :
    2 * (∑ i ∈ Finset.range (W+1), i) = W*(W+1) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- The three independent weights select the three bit totals.
Doubling keeps all coefficients integral, including for odd widths. -/
theorem copy_bit_steps (I : Input) (h : (Exec.core I).length = 0) (p q t : ℕ) :
    let W := Reader.pairWidth 0 I.n
    2 * (∑ j ∈ Finset.range (2*W+2), copyReading I (copyCharge p q t) j) =
      (2*p+3*q+2*t)*W*(W+1) := by
  let W := Reader.pairWidth 0 I.n
  let cost := copyReading I (copyCharge p q t)
  have pairs : (∑ i ∈ Finset.range (W+1), (cost i + cost (W+1+i))) =
      ∑ i ∈ Finset.range (W+1), ((p+q+t)*W + q*i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have le : i ≤ W := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨left, right⟩ := copy_readings I h (copyCharge p q t) i le
    unfold cost
    rw [left, right, paired_charge W i p q t le]
  change 2 * (∑ j ∈ Finset.range (2*W+2), cost j) = (2*p+3*q+2*t)*W*(W+1)
  rw [show 2*W+2 = W+1+(W+1) by omega, Finset.sum_range_add, ← Finset.sum_add_distrib,
    pairs, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum, Nat.mul_add, Nat.mul_left_comm 2 q, twice_sum]
  ring

end HasseCounting.Stack.SampleSweep.Segment
