import HasseEdgeFactors

/-! Supply the original forward-difference certificate as well as the
pointwise sign theorem. Horner's rule writes the next polynomial as
c + (t-5)g. The constant drops out of every positive difference. -/
namespace HasseCounting.Stack.Pivot
open Differences
set_option maxHeartbeats 2000000

private theorem zero_difference (j a : ℕ) : difference j (fun _ => (0 : ℤ)) a = 0 := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [change_one, ih, ih, sub_self]

private theorem nonneg_differences (p : Coeffs) (ok : p.all (fun a => decide (0 ≤ a)) = true) :
    ∀ j a : ℕ, 5 ≤ a → 0 ≤ difference j (fun t => value ((t : ℤ)-5) p) a := by
  induction p with
  | nil => exact fun j a _ => (zero_difference j a).ge
  | cons c p ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    let f := fun t : ℕ => (t : ℤ)-5
    let g := fun t : ℕ => value (f t) p
    intro j a ha
    have pos : 0 ≤ f a := by unfold f; omega
    have tail (j b : ℕ) (hb : 5 ≤ b) : 0 ≤ difference j g b := ih ok.2 j b hb
    cases j with
    | zero =>
      change 0 ≤ c + f a * g a
      exact add_nonneg ok.1 (mul_nonneg pos (tail 0 a ha))
    | succ j =>
      have inc (b : ℕ) : f (b+1) = f b + 1 := by unfold f; omega
      have strip : difference (j+1) (fun b => value ((b : ℤ)-5) (c :: p)) a =
          difference (j+1) (fun b => f b * g b) a := by
        rw [difference, difference]
        simp only [value, add_sub_add_left_eq_sub, f, g]
      rw [strip, affine_mul f g 1 inc]
      exact add_nonneg (mul_nonneg pos (tail (j+1) a ha))
        (mul_nonneg (by positivity) (tail j (a+1) (by omega)))

set_option maxRecDepth 16000 in
private theorem positive_coeffs :
    (expand factors).all (fun a => decide (0 ≤ a)) = true := by
  decide +kernel

theorem edge_difference_nonpos (j a : ℕ) (ha : 5 ≤ a) :
    difference j SampleSweep.Segment.edgeDet a ≤ 0 := by
  let g := fun t : ℕ => value ((t : ℤ)-5) (expand factors)
  have eq : difference j SampleSweep.Segment.edgeDet a = -difference j g a := by
    induction j generalizing a with
    | zero => exact determinant_eq a (by omega)
    | succ j ih =>
      rw [change_one, ih (a+1) (by omega), ih a ha, change_one]
      ring
  rw [eq, neg_nonpos]
  exact nonneg_differences _ positive_coeffs j a ha

end HasseCounting.Stack.Pivot

namespace HasseCounting.Stack.SampleSweep.Segment

theorem edge_system_signs : EdgeSystemSigns := by
  refine ⟨?_, ?_, ?_, fun j _ => Pivot.edge_difference_nonpos j 5 le_rfl⟩
  · exact not_lt.mp (mt (edge_det_negative 2 le_rfl).mp (by decide))
  · exact (edge_det_negative 3 (by decide)).mpr (by decide)
  · exact not_lt.mp (mt (edge_det_negative 4 (by decide)).mp (by decide))

end HasseCounting.Stack.SampleSweep.Segment
