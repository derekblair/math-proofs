import HasseEdgeBlock252
import HasseDetWords

/-! The block result is a sum of population counts on the original
degree-six polynomial. Translate by two to prove all field bounds
using nonnegative coefficients. -/
namespace HasseCounting.Stack.Minor.Tails.Block252
open Packing Differences
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

private def shifted (x : ℕ) :=
  10293839962685775000 + x*(32419692069575062500 + x*(42448321897319531250 +
    x*(29582013529021921875 + x*(11574677569504500000 +
    x*(2411269592659200000 + x*208971104256000000)))))

private def coeff (k : ℕ) := coefficients.getD k 0

private theorem eval (x : ℤ) : poly 6 coeff x = Pivot.value x coefficients := by
  norm_num [poly, Finset.sum_range_succ, coeff, coefficients, Pivot.value, List.getD]
  ring

private theorem bound (i : ℕ) (hi : i < 60555267) :
    0 ≤ Pivot.value ((2+i : ℕ) : ℤ) coefficients ∧
    Pivot.value ((2+i : ℕ) : ℤ) coefficients < 2^213 := by
  have eq : Pivot.value ((2+i : ℕ) : ℤ) coefficients = (shifted i : ℤ) := by
    simp only [coefficients, Pivot.value, shifted]
    push_cast
    ring
  have mono : shifted i ≤ shifted 60555266 := by
    have hi' : i ≤ 60555266 := by omega
    unfold shifted
    gcongr
  rw [eq]
  exact ⟨by positivity, by exact_mod_cast mono.trans_lt (by decide +kernel : shifted 60555266 < 2^213)⟩

def bits (i : ℕ) := ones (Pivot.value ((2+i : ℕ) : ℤ) coefficients).toNat

private theorem segment_sum (s B n : ℕ) (room : s+n*B ≤ 60555267) :
    segment s B n = ∑ i ∈ Finset.range (n*B), bits (s+i) := by
  let z := ((2+s : ℕ) : ℤ)
  have index (a i : ℕ) : z + B*(a : ℤ) + i = ((2+(s+(i+B*a)) : ℕ) : ℤ) := by
    unfold z
    push_cast
    ring
  have fit (a : ℕ) (ha : a < n) (i : ℕ) (hi : i < B) :
      0 ≤ poly 6 coeff (z+B*(a : ℤ)+i) ∧ poly 6 coeff (z+B*(a : ℤ)+i) < 2^213 := by
    have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul, Nat.mul_comm a B] at h
    rw [eval, index]
    exact bound _ (by omega)
  have init : segment s B n = ParallelBits.run 213 B 6 n (rowAt 6 coeff 213 B z 0) := by
    unfold segment
    apply congrArg (ParallelBits.run 213 B 6 n)
    funext k
    unfold rowAt
    refine congrArg (fun f => difference k f 0) ?_
    funext a
    rw [valueAt, ← geometric_poly _ _ _ _ _ (by decide)]
    simp only [eval, z]
  rw [init, ParallelBits.run_eq, countBlocks_eq _ _ _ _ z n fit, Det.sum_blocks]
  simp only [eval, index, bits]

private theorem slice_sum (i : ℕ) :
    slice i = ∑ j ∈ Finset.range (cut (i+1)-cut i), bits (cut i+j) := by
  have room : cut i ≤ cut (i+1) ∧ cut (i+1) ≤ 60555267 := by
    unfold cut
    split_ifs <;> omega
  let n := cut (i+1)-cut i
  let r := n % 16384
  let m := n / 16384
  have splitSize : r + m*16384 = n := by
    unfold r m
    rw [Nat.mul_comm, Nat.mod_add_div]
  change segment (cut i) r 1 + segment (cut i+r) 16384 m = ∑ j ∈ Finset.range n, bits (cut i+j)
  rw [segment_sum _ r 1 (by omega), segment_sum _ 16384 m (by omega), one_mul]
  conv_rhs => rw [← splitSize, Finset.sum_range_add]
  simp only [Nat.add_assoc]

theorem sum_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, slice i) = ∑ i ∈ Finset.range (cut n), bits i := by
  induction n with
  | zero => simp [cut]
  | succ n ih =>
    have le : cut n ≤ cut (n+1) := by unfold cut; split_ifs <;> omega
    rw [Finset.sum_range_succ, ih, slice_sum, ← Finset.sum_range_add, Nat.add_sub_of_le le]

end HasseCounting.Stack.Minor.Tails.Block252
