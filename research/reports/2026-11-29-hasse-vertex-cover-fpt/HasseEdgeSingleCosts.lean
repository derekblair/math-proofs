import HasseEdgePositive
import HasseGridBitLoop
import HasseDetWords

/-! Charge the short exceptional prefix explicitly. On the positive
tail, count set bits of the normalized polynomial, either directly or
by forward differences in blocks of any positive length. -/
namespace HasseCounting.Stack.Minor.Tails
open Residue
set_option maxHeartbeats 1800000

def early (x : ℤ) :=
  ((List.range ((job x).first - 2)).map fun i =>
    fastInspection 320 (recover (i+2) x)).sum

def Job.size (j : Job) := 60555269 - j.first

def Job.bits (j : Job) (i : ℕ) :=
  ones (Pivot.value ((j.first + i : ℕ) : ℤ) j.coeffs).toNat

def Job.count (j : Job) := ∑ i ∈ Finset.range j.size, j.bits i

theorem single_price (x : ℤ) (ok : fits x (job x) = true) :
    Dyadic.price x = early x + (job x).count := by
  have bounds := ok
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at bounds
  obtain ⟨⟨lo,hi,_⟩,_⟩ := bounds
  have length : 60555267 = (job x).first - 2 + (job x).size := by unfold Job.size; omega
  rw [Dyadic.price, length, Finset.sum_range_add, early, sum_range_list, Job.count]
  refine congrArg (Nat.add _) (Finset.sum_congr rfl fun i hi' => ?_)
  have ne := Finset.mem_range.mp hi'
  unfold Job.size at ne
  rw [show (job x).first-2+i+2 = (job x).first+i by omega]
  exact (price_at ok (Nat.le_add_right _ i) (by omega)).2.2

private def coeff : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: p, i+1 => coeff p i

private theorem horner (p : List ℤ) (z : ℤ) :
    (∑ k ∈ Finset.range p.length, coeff p k * z^k) = Pivot.value z p := by
  induction p with
  | nil => simp [Pivot.value]
  | cons c p ih =>
    rw [List.length_cons, Finset.sum_range_succ', Pivot.value, ← ih, Finset.mul_sum,
      coeff, pow_zero, mul_one, add_comm c]
    refine congrArg (· + c) (Finset.sum_congr rfl fun k _ => ?_)
    rw [coeff, pow_succ]
    ring

private theorem poly_eq {x : ℤ} {j : Job} (ok : fits x j = true) (z : ℤ) :
    Packing.poly (j.coeffs.length-1) (coeff j.coeffs) z = Pivot.value z j.coeffs := by
  have nz : j.coeffs ≠ [] := by
    intro h
    simp [fits, h, Pivot.value] at ok
  have pos := List.length_pos_iff.mpr nz
  rw [Packing.poly, Nat.sub_add_cancel pos, horner]

/-- A scalar prefix leaves exactly a whole number of B-field blocks.
The checked endpoint of each job determines its field width. -/
def Job.blocks (j : Job) (B : ℕ) :=
  let r := j.size % B
  let d := j.coeffs.length - 1
  (∑ i ∈ Finset.range r, j.bits i) + Packing.countBlocks d (j.size / B)
    (Packing.rowAt d (coeff j.coeffs) j.width B ((j.first + r : ℕ) : ℤ) 0)

theorem blocks_eq {x : ℤ} {j : Job} (ok : fits x j = true) (B : ℕ) :
    j.blocks B = j.count := by
  let r := j.size % B
  let n := j.size / B
  let z := ((j.first + r : ℕ) : ℤ)
  have length : r + n*B = j.size := by
    unfold r n
    rw [Nat.mul_comm, Nat.mod_add_div]
  have index (a i : ℕ) :
      z+B*(a : ℤ)+i = ((j.first+(r+(i+B*a)) : ℕ) : ℤ) := by
    unfold z
    push_cast
    ring
  have fit (a : ℕ) (ha : a < n) (i : ℕ) (hi : i < B) :
      0 ≤ Packing.poly (j.coeffs.length-1) (coeff j.coeffs) (z+B*(a : ℤ)+i) ∧
      Packing.poly (j.coeffs.length-1) (coeff j.coeffs) (z+B*(a : ℤ)+i) < 2^j.width := by
    have bound := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul, Nat.mul_comm a B] at bound
    have inside : r + (i+B*a) < j.size := by omega
    unfold Job.size at inside
    have h := price_at ok (Nat.le_add_right j.first (r+(i+B*a))) (by omega)
    rw [poly_eq ok, index]
    exact ⟨h.1.le,h.2.1⟩
  have run := Packing.countBlocks_eq (j.coeffs.length-1) (coeff j.coeffs) j.width B z n fit
  change (∑ i ∈ Finset.range r, j.bits i) + Packing.countBlocks (j.coeffs.length-1) n
    (Packing.rowAt (j.coeffs.length-1) (coeff j.coeffs) j.width B z 0) = j.count
  rw [run, Job.count, ← length, Finset.sum_range_add, Det.sum_blocks]
  simp only [poly_eq ok, index, Job.bits]

def Job.packed (j : Job) (B : ℕ) :=
  let r := j.size % B
  let d := j.coeffs.length - 1
  let head := ((List.range r).map fun i =>
    ParallelBits.count 8 (Pivot.value ((j.first+i : ℕ) : ℤ) j.coeffs).toNat).sum
  head + ParallelBits.run j.width B d (j.size / B)
    (Packing.rowAt d (coeff j.coeffs) j.width B ((j.first+r : ℕ) : ℤ) 0)

theorem packed_eq (j : Job) (B : ℕ) : j.packed B = j.blocks B := by
  simp only [Job.packed, Job.blocks, ParallelBits.count_eq, ParallelBits.run_eq,
    sum_range_list, Job.bits]

end HasseCounting.Stack.Minor.Tails
