import HasseGridGeometric
import HasseEdgeSingleCosts

/-! Recompute any interval of a normalized job without enumerating the
individual fields. Each of sixteen certificates starts from the polynomial,
so a slice does not depend on an unchecked continuation from its neighbor. -/
namespace HasseCounting.Stack.Minor.Tails
open Packing Differences
set_option maxHeartbeats 2000000

private theorem width_pos {x : ℤ} {j : Job} (ok : fits x j = true) : 0 < j.width := by
  have bounds := ok
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at bounds
  obtain ⟨⟨_, hi, _⟩, _⟩ := bounds
  obtain ⟨pos, small, _⟩ := price_at ok le_rfl hi
  by_contra! h
  rw [show j.width = 0 by omega, pow_zero] at small
  omega

/-- The row is a difference table with stride B. Within an entry the
geometric recurrence uses stride one. -/
def Job.seed (j : Job) (s B k : ℕ) : ℤ :=
  difference k (fun a => geometric j.width B (j.coeffs.length-1+1)
    (fun i => Pivot.value (((j.first+s : ℕ) : ℤ) + B*(a : ℤ) + i) j.coeffs)) 0

theorem seed_eq {x : ℤ} {j : Job} (ok : fits x j = true) (s B : ℕ) :
    j.seed s B = rowAt (j.coeffs.length-1) (coeff j.coeffs) j.width B
      ((j.first+s : ℕ) : ℤ) 0 := by
  funext k
  unfold Job.seed rowAt
  refine congrArg (fun f => difference k f 0) ?_
  funext a
  rw [valueAt, ← geometric_poly _ _ _ _ _ (width_pos ok)]
  simp only [poly_eq ok]

def Job.segment (j : Job) (s B n : ℕ) :=
  ParallelBits.run j.width B (j.coeffs.length-1) n (j.seed s B)

theorem segment_eq {x : ℤ} {j : Job} (ok : fits x j = true) (s B n : ℕ)
    (room : s + n*B ≤ j.size) :
    j.segment s B n = ∑ i ∈ Finset.range (n*B), j.bits (s+i) := by
  let z := ((j.first+s : ℕ) : ℤ)
  have index (a i : ℕ) : z + B*(a : ℤ) + i = ((j.first+(s+(i+B*a)) : ℕ) : ℤ) := by
    unfold z
    push_cast
    ring
  have fit (a : ℕ) (ha : a < n) (i : ℕ) (hi : i < B) :
      0 ≤ poly (j.coeffs.length-1) (coeff j.coeffs) (z+B*(a : ℤ)+i) ∧
      poly (j.coeffs.length-1) (coeff j.coeffs) (z+B*(a : ℤ)+i) < 2^j.width := by
    have bound := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul, Nat.mul_comm a B] at bound
    unfold Job.size at room
    have h := price_at ok (Nat.le_add_right j.first (s+(i+B*a))) (by omega)
    rw [poly_eq ok, index]
    exact ⟨h.1.le, h.2.1⟩
  rw [Job.segment, seed_eq ok, ParallelBits.run_eq, countBlocks_eq _ _ _ _ z n fit,
    Det.sum_blocks]
  simp only [poly_eq ok, index, Job.bits]

/-- One shorter block followed by whole blocks. -/
def Job.interval (j : Job) (s n B : ℕ) :=
  let r := n % B
  j.segment s r 1 + j.segment (s+r) B (n/B)

theorem interval_eq {x : ℤ} {j : Job} (ok : fits x j = true) (s n B : ℕ)
    (room : s + n ≤ j.size) :
    j.interval s n B = ∑ i ∈ Finset.range n, j.bits (s+i) := by
  let r := n % B
  let m := n / B
  have splitSize : r + m*B = n := by
    unfold r m
    rw [Nat.mul_comm, Nat.mod_add_div]
  change j.segment s r 1 + j.segment (s+r) B m = _
  rw [segment_eq ok s r 1 (by omega), segment_eq ok (s+r) B m (by omega), one_mul]
  conv_rhs => rw [← splitSize, Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- Use fifteen equal lengths, clipped for a shorter job. The last
slice takes all the remaining points, including any extra endpoints. -/
def Job.cut (j : Job) (i : ℕ) :=
  if i < 16 then min (3784704*i) j.size else j.size

def Job.slice (j : Job) (i : ℕ) :=
  j.interval (j.cut i) (j.cut (i+1) - j.cut i) 16384

theorem slices_eq {x : ℤ} {j : Job} (ok : fits x j = true) :
    (∑ i ∈ Finset.range 16, j.slice i) = j.count := by
  have prefixSum (n : ℕ) :
      (∑ i ∈ Finset.range n, j.slice i) = ∑ i ∈ Finset.range (j.cut n), j.bits i := by
    induction n with
    | zero => simp [Job.cut]
    | succ n ih =>
      have bounds : j.cut n ≤ j.cut (n+1) ∧ j.cut (n+1) ≤ j.size := by
        unfold Job.cut
        split_ifs <;> omega
      have parts := Nat.add_sub_of_le bounds.1
      rw [Finset.sum_range_succ, ih, Job.slice,
        interval_eq ok (j.cut n) (j.cut (n+1) - j.cut n) 16384 (parts.le.trans bounds.2),
        ← Finset.sum_range_add, parts]
  exact prefixSum 16

end HasseCounting.Stack.Minor.Tails
