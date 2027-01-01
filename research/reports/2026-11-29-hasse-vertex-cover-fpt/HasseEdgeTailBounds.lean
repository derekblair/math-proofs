import HasseEdgeRemainder
import HasseEdgePrefixes

/-! Bound the unfinished positive bit sums by the total number of bits
in their fields. The endpoint test for each field is independent of
the popcounts. -/
namespace HasseCounting.Stack
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Minor.Tails

private theorem job_upper {x : ℤ} {j : Job} (ok : fits x j = true) :
    j.count ≤ j.size * j.width := by
  have one (i : ℕ) (hi : i ∈ Finset.range j.size) : j.bits i ≤ j.width := by
    have inside := Finset.mem_range.mp hi
    unfold Job.size at inside
    have h := price_at ok (Nat.le_add_right j.first i) (by omega)
    let z := Pivot.value ((j.first + i : ℕ) : ℤ) j.coeffs
    have fit : (z.toNat : ℤ) < 2^j.width := by
      rw [Int.toNat_of_nonneg (show 0 ≤ z from h.1.le)]
      exact h.2.1
    exact Affine.ones_upper (x := z.toNat) (w := j.width) (by exact_mod_cast fit)
  calc
    j.count ≤ ∑ _i ∈ Finset.range j.size, j.width := Finset.sum_le_sum one
    _ = j.size * j.width := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem row_upper (xs : List ℤ) (ok : xs.all (fun x => fits x (job x)) = true) :
    (xs.map fun x => (job x).count).sum ≤
      (xs.map fun x => (job x).size * (job x).width).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (job_upper ok.1) (ih ok.2)

theorem count_upper : totalJobs Job.count ≤ 77962725999390 := by
  rewrite [totalJobs, ← width_total]
  exact Finset.sum_le_sum fun b hb =>
    row_upper (Residue.singleCodes b) (Bool.and_eq_true_iff.mp (codes_valid b hb)).2

end Minor.Tails

theorem edge_tail_tight : 152584961755931 ≤ edgeTail ∧ edgeTail ≤ 230547687755321 := by
  have by_width (x : ℕ) (upper : x ≤ 77962725999390) :
      152584961755931 ≤ 2961841881949 + (149623119873982 + x) ∧
        2961841881949 + (149623119873982 + x) ≤ 230547687755321 := by omega
  rewrite [edge_tail_split, Minor.Tails.split_remainder]
  exact by_width _ Minor.Tails.count_upper

namespace SampleSweep.Segment

/-- Each of the two 745-digit times agrees with its first 730 predicted digits. -/
theorem edge_leading_3 : Leading 0 edgePaired3 15 :=
  leading_of_bounds edge_tail_tight edge_prediction_3 (by decide) (by decide) (by decide)

/-- Once the field widths are known, matching the low 46 bits of any one
clock suffices for all eight budgets via edge_absolute_predictions. -/
theorem edge_residues_46 :
    EdgeResidues 0 edgePaired3 (2^46) ∧ EdgeResidues 1 edgePaired4 (2^46) ∧
    EdgeResidues 2 edgePaired5 (2^46) ∧ EdgeResidues 3 edgePaired6 (2^46) :=
  edge_residues_of_bounds edge_tail_tight (by decide) (by decide)

end SampleSweep.Segment
end HasseCounting.Stack
