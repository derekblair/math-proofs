import HasseLagrange

/-! The cost of the Lagrange stage within a polynomial bound. The costs of the stage's parts
are polynomials in their arguments; on `k` pairs of width `Wp ≥ 1`, with the output's width at
most `Wp`, the stage costs at most `2^12 (k+1)^3 (Wp+1)^2` transitions. Each bound follows by
expanding the costs: every monomial of the difference has a nonnegative coefficient. -/

namespace HasseCounting.Stack.Lagrange

open HasseCounting.Stack Odometer Arith Routines Records Grid Layout

/-- The multiplication's cost at width `w`. -/
theorem mulCost_eq (w : ℕ) : mulCost w = 2*w*w + 7*w + 5 := by
  simp only [mulCost, Mul.ticks]
  ring

/-- The pair multiplication's cost at width `w`. -/
theorem pairMulCost_eq (w : ℕ) : pairMulCost w = 4*w*w + 26*w + 22 := by
  simp only [pairMulCost, mulCost_eq]
  ring

/-- The pair addition's cost at width `w`. -/
theorem pairAddCost_eq (w : ℕ) : pairAddCost w = 6*w*w + 57*w + 51 := by
  simp only [pairAddCost, mulCost_eq]
  ring

/-- The record read's cost for `i` records of width `W`. -/
theorem readCost_eq (i W : ℕ) : Records.readCost i W = 3*i*W + 3*i + 4*W + 5 := by
  simp only [Records.readCost]
  ring

/-- The doubling's cost at width `p`. -/
theorem dblCost_eq (p : ℕ) : dblCost p = 5*p + 5 := by
  simp only [dblCost]
  ring

/-- The division's ticks for a word of width `n` at width `w`. -/
theorem divTicks_eq (n w : ℕ) : Div.ticks n w = 4*n*w + 5*n + 1 := by
  simp only [Div.ticks]
  ring

/-- The cost of the point read of a pass: below `2^5 (k+1) (Wp+1)`. -/
theorem readPointCost_bound (k Wp : ℕ) : readPointCost k Wp ≤ 2^5 * (k+1) * (Wp+1) := by
  simp only [readPointCost, readCost_eq]
  ring_nf
  omega

/-- The cost of the weight multiplication of a pass: below `2^7 (Wp+1)^2`. -/
theorem mulWeightCost_bound (Wp : ℕ) : mulWeightCost Wp ≤ 2^7 * (Wp+1)^2 := by
  simp only [mulWeightCost, pairMulCost_eq]
  ring_nf
  omega

/-- The cost of the inner loop: below `2^9 (k+1)^2 (Wp+1)^2`. -/
theorem lagInnerLoopCost_bound (k Wp : ℕ) : lagInnerLoopCost k Wp ≤ 2^9 * (k+1)^2 * (Wp+1)^2 := by
  simp only [lagInnerLoopCost, lagInnerCost, readPointCost, mulWeightCost, readCost_eq,
    pairMulCost_eq]
  ring_nf
  omega

/-- The cost of the one weight of a pass at width `Wp ≥ 1`: `6 Wp`. -/
theorem oneWeightCost_eq {Wp : ℕ} (hWp : 1 ≤ Wp) : oneWeightCost Wp = 6*Wp := by
  obtain ⟨Wp, rfl⟩ := Nat.exists_eq_add_of_le hWp
  simp only [oneWeightCost]
  omega

/-- The cost of the outer loop at width `Wp ≥ 1`: below `2^11 (k+1)^3 (Wp+1)^2`. -/
theorem lagOuterLoopCost_bound (k Wp : ℕ) (hWp : 1 ≤ Wp) :
    lagOuterLoopCost k Wp ≤ 2^11 * (k+1)^3 * (Wp+1)^2 := by
  obtain ⟨Wp, rfl⟩ := Nat.exists_eq_add_of_le hWp
  simp only [lagOuterLoopCost, lagOuterCost, readRecordCost, oneWeightCost, lagInnerLoopCost,
    lagInnerCost, readPointCost, mulWeightCost, addTermCost, readCost_eq, pairMulCost_eq,
    pairAddCost_eq, Nat.add_sub_cancel_left]
  ring_nf
  omega

/-- The preparation's cost at width `Wp ≥ 1`: below `2^5 (k+1) (Wp+1)`. -/
theorem lagSetupCost_bound (k Wp : ℕ) (hWp : 1 ≤ Wp) :
    lagSetupCost k Wp ≤ 2^5 * (k+1) * (Wp+1) := by
  obtain ⟨Wp, rfl⟩ := Nat.exists_eq_add_of_le hWp
  simp only [lagSetupCost, dblCost_eq, Nat.add_sub_cancel_left]
  ring_nf
  omega

/-- The finish's cost at width `Wp ≥ 1`: below `2^7 (k+1) (Wp+1)^2` when the output's width
is at most the pair width. -/
theorem lagFinishCost_bound (k Wp w : ℕ) (hWp : 1 ≤ Wp) (hw : w ≤ Wp) :
    lagFinishCost k Wp w ≤ 2^7 * (k+1) * (Wp+1)^2 := by
  obtain ⟨Wp, rfl⟩ := Nat.exists_eq_add_of_le hWp
  simp only [lagFinishCost, lagDivCost, lagCleanupCost, divTicks_eq, Nat.add_sub_cancel_left]
  ring_nf
  omega

/-- In one inner pass the record scan costs O(k Wp) and the word
arithmetic costs O(Wp²). Only the scan incurs the third factor of k. -/
theorem lagrangeCost_mixed (k Wp w : ℕ) (hWp : 1 ≤ Wp) (hw : w ≤ Wp) :
    lagrangeCost k Wp w ≤ 2^12 * (k+1)^2 * (Wp+1) * (Wp+k+1) := by
  obtain ⟨Wp, rfl⟩ := Nat.exists_eq_add_of_le hWp
  simp only [lagrangeCost, lagSetupCost, lagOuterLoopCost, lagFinishCost, lagOuterCost,
    lagInnerLoopCost, lagInnerCost, readPointCost, readRecordCost, mulWeightCost, oneWeightCost,
    addTermCost, lagDivCost, lagCleanupCost, readCost_eq, pairMulCost_eq, pairAddCost_eq,
    dblCost_eq, divTicks_eq, Nat.add_sub_cancel_left]
  ring_nf
  omega

/-- Coarser product form for a stage with a common exponent for
the number of records and the width. -/
theorem lagrangeCost_bound (k Wp w : ℕ) (hWp : 1 ≤ Wp) (hw : w ≤ Wp) :
    lagrangeCost k Wp w ≤ 2^12 * (k+1)^3 * (Wp+1)^2 := by
  refine (lagrangeCost_mixed k Wp w hWp hw).trans ?_
  calc
    _ ≤ 2^12 * (k+1)^2 * (Wp+1) * ((Wp+1)*(k+1)) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := by ring

end HasseCounting.Stack.Lagrange
