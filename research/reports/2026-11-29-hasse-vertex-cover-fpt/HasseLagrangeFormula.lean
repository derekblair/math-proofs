import HasseLagrangeTime

/-! Sum the exact reconstruction clock without enumerating the pairs.
Increasing the table length adds one column to every old row and one
new row. Off the diagonal their combined cost is affine in the old
index. Double the clock to keep all intermediate identities in ℕ. -/
namespace HasseCounting.Stack.Lagrange
set_option maxHeartbeats 2000000

private theorem twice_affine (a b k : ℕ) :
    2 * (∑ i ∈ Finset.range k, (a*i+b)) + a*k = a*k^2 + 2*k*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc
      _ = (2 * (∑ i ∈ Finset.range k, (a*i+b)) + a*k) + (2*(a*k+b)+a) := by ring
      _ = _ := by rw [ih]; ring

/-- Combined charge for the two orientations of a new unordered pair,
including the extra restoration step in the old row. -/
private theorem new_pair (k W i : ℕ) (hi : i < k) :
    innerStepTicks W i k + 2 + (innerStepTicks W k i + 1) =
      (6*W+11)*i + ((6*W+5)*k + 8*W^2 + 114*W + 125) := by
  have le : i+1 ≤ k+1 := by omega
  simp only [innerStepTicks, ite_eq_right hi.ne, ite_eq_right hi.ne', min_eq_left le,
    min_eq_right le, readPointCost, readCost_eq, mulWeightCost, pairMulCost_eq]
  ring

private theorem outer_grow (k W : ℕ) :
    outerTicks (k+1) W = outerTicks k W +
      (∑ i ∈ Finset.range k, ((6*W+11)*i + ((6*W+5)*k + 8*W^2 + 114*W + 125))) +
      (readRecordCost k W + oneWeightCost W + (innerStepTicks W k k + 1) +
        (k+1) + 2 + addTermCost W + 1) + 1 := by
  have old (i : ℕ) : outerStepTicks (k+1) W i + 1 =
      (outerStepTicks k W i + 1) + (innerStepTicks W i k + 2) := by
    unfold outerStepTicks innerTicks
    rw [Finset.sum_range_succ]
    omega
  have last : outerStepTicks (k+1) W k + 1 =
      (∑ i ∈ Finset.range k, (innerStepTicks W k i + 1)) +
      (readRecordCost k W + oneWeightCost W + (innerStepTicks W k k + 1) +
        (k+1) + 2 + addTermCost W + 1) := by
    unfold outerStepTicks innerTicks
    rw [Finset.sum_range_succ]
    omega
  have pairs : (∑ i ∈ Finset.range k,
      (innerStepTicks W i k + 2 + (innerStepTicks W k i + 1))) =
      ∑ i ∈ Finset.range k, ((6*W+11)*i + ((6*W+5)*k + 8*W^2 + 114*W + 125)) :=
    Finset.sum_congr rfl (fun i hi => new_pair k W i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib] at pairs
  have oldSum : (∑ i ∈ Finset.range k, (outerStepTicks (k+1) W i + 1)) =
      ∑ i ∈ Finset.range k, ((outerStepTicks k W i + 1) + (innerStepTicks W i k + 2)) :=
    Finset.sum_congr rfl (fun i _ => old i)
  unfold outerTicks
  rw [Finset.sum_range_succ, last, oldSum, Finset.sum_add_distrib, ← pairs]
  omega

private def twiceOuter (k W : ℕ) :=
  (6*W+7)*k^3 + (8*W^2+108*W+121)*k^2 + (12*W^2+112*W+104)*k + 4

private theorem twice_outer (k W : ℕ) (hw : 1 ≤ W) :
    2 * outerTicks k W = twiceOuter k W := by
  induction k with
  | zero => simp [outerTicks, twiceOuter]
  | succ k ih =>
    let a := 6*W+11
    let b := (6*W+5)*k + 8*W^2 + 114*W + 125
    suffices h : 2 * outerTicks (k+1) W + a*k = twiceOuter (k+1) W + a*k from
      Nat.add_right_cancel h
    rw [outer_grow]
    calc
      _ = 2 * outerTicks k W + (2 * (∑ i ∈ Finset.range k, (a*i+b)) + a*k) +
          2 * (readRecordCost k W + oneWeightCost W + (innerStepTicks W k k + 1) +
            (k+1) + 2 + addTermCost W + 1) + 2 := by dsimp only [a, b]; ring
      _ = _ := by
        rw [ih, twice_affine]
        dsimp only [a, b]
        obtain ⟨v, rfl⟩ : ∃ v, W = v+1 := ⟨W-1, by omega⟩
        unfold twiceOuter readRecordCost oneWeightCost innerStepTicks addTermCost
        rw [readCost_eq, Nat.add_sub_cancel, min_self, ite_eq_left rfl, pairMulCost_eq, pairAddCost_eq]
        ring

/-- Constant number of arithmetic operations even for the full grid.
The two signs are those of the accumulated numerator and denominator. -/
def closedTicks (k W w : ℕ) (sx sy : Bool) : ℕ :=
  let s := (if sx then 1 else 0) + (if sy then 1 else 0)
  ((6*W+7)*k^3 + (8*W^2+108*W+121)*k^2 + (12*W^2+116*W+112)*k +
    8*W^2 + (86+4*s)*W + 10*w + 92 + 4*s) / 2

theorem lagrangeTicks_closed (k W w : ℕ) (sx sy : Bool) (hp : 1 ≤ W) (hw : w ≤ W) :
    lagrangeTicks k W w sx sy = closedTicks k W w sx sy := by
  have half {m n : ℕ} (eq : 2*m = n) : m = n/2 := by omega
  dsimp only [closedTicks]
  apply half
  calc
    _ = 2 * outerTicks k W + 2 * (lagSetupCost k W + finishTicks k W w sx sy) := by
      unfold lagrangeTicks
      ring
    _ = _ := by
      rw [twice_outer k W hp]
      obtain ⟨v, rfl⟩ : ∃ v, W = v+1 := ⟨W-1, by omega⟩
      have diff := Nat.sub_add_cancel hw
      unfold twiceOuter lagSetupCost finishTicks Routines.divCost lagCleanupCost
      rw [dblCost_eq, Nat.add_sub_cancel, divTicks_eq]
      cases sx <;> cases sy <;> simp <;> ring_nf <;> omega

end HasseCounting.Stack.Lagrange
