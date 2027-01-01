import HasseEdgeWindows

/-! Read the uncut clocks before computing either grid table. The high
digits are unconditional. For the low bits one may choose either
controller independently at each size. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Minor Odometer
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

private theorem point_bound (t W : ℕ) :
    edgeVisits t (inspection W) ≤ (W+3) * 26025 := by
  have bound (xs : List ℤ) :
      (xs.map (inspection W)).sum ≤ (W+3) * (xs.map (fun _ => (1:ℕ))).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have cnt := List.count_le_length (a := true) (l := enc (W+1) x)
      rw [enc_length] at cnt
      have one : inspection W x ≤ W+3 := by
        unfold inspection bad
        split <;> omega
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add one ih
  obtain ⟨N, sizeN⟩ : ∃ N, (2:ℕ)^(10+6) = N := ⟨_, rfl⟩
  rw [← Fixed.visits_per_point t, edgeVisits, edgeVisits, visitsSum, visitsSum, sizeN,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => bound _

theorem edge_inspection_limit (n : ℕ) :
    Layout.gridInspections 2 n ≤ Layout.points 2 n * ((Layout.width 2 n+3)*26025) := by
  have h := Finset.sum_le_sum (s := Finset.range (Layout.points 2 n))
    (fun j _ => point_bound (j+1) (Layout.width 2 n))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  exact h

/-- The input has m+3 labels. True selects the adaptive controller. -/
def reading (m : ℕ) (adaptive : Bool) :=
  if adaptive then (adaptiveLiteral (oneEdge m)).result.last
  else (pairedLiteral (oneEdge m)).result.last

private theorem from_budget {m p : ℕ} (h : EdgeBudgets m p) (b : Bool) :
    reading m b = p + (if b then 11 else 0) := by
  have cuts (fuel : ℕ) :
      (pairedTicks (oneEdge m) ≤ fuel ↔ p ≤ fuel) ∧
      (adaptiveTicks (oneEdge m) ≤ fuel ↔ p+11 ≤ fuel) := by
    simpa [paired_budget, adaptive_budget] using
      h fuel (encodeCount (count (oneEdge m)))
  cases b
  · change (pairedLiteral (oneEdge m)).result.last = p
    rw [paired_time]
    exact le_antisymm ((cuts _).1.mpr le_rfl) ((cuts _).1.mp le_rfl)
  · change (adaptiveLiteral (oneEdge m)).result.last = p+11
    rw [adaptive_time]
    exact le_antisymm ((cuts _).2.mpr le_rfl) ((cuts _).2.mp le_rfl)

private def Row (m p w low residue : ℕ) : Prop :=
  ∀ b : Bool,
    let k := if b then 11 else 0
    reading m b / 10^22 = (p + k) / 10^22 ∧
    (reading m b % 2^w = low+k ↔ Layout.gridInspections 2 (m+3) % 2^w = residue) ∧
    (p+k) % 2^w = low+k

private theorem row {m o g i w low residue : ℕ}
    (outside : outsideTicks (oneEdge m) = o)
    (fixed : gridFixed 2 (m+3) = g)
    (unit : unitRoot 2 (m+3) [1,1,1,0,0,0,0,0,0,0,0] = edgeUnitPrice (Reader.pairWidth 2 (m+3)))
    (fit : i ≤ Layout.points 2 (m+3) * ((Layout.width 2 (m+3)+3)*26025))
    (digits : (edgeTime m o g (replayBase m) +
      Layout.points 2 (m+3) * ((Layout.width 2 (m+3)+3)*26025) + 11) / 10^22 =
      edgeTime m o g (replayBase m) / 10^22)
    (bits : (edgeTime m o g (replayBase m) + i) % 2^w = low)
    (room : low+11 < 2^w) (res : i % 2^w = residue) :
    Row m (edgeTime m o (g+i) (replayBase m)) w low residue := by
  have interval {c x i k u : ℕ} (hx : x ≤ u) (hi : i ≤ u) (hk : k ≤ 11)
      (hd : (c+u+11) / 10^22 = c / 10^22) :
      (c+x+k) / 10^22 = (c+i+k) / 10^22 := by omega
  have base : edgeUnsigned m = replayBase m := by
    simp only [edgeUnsigned, unit, edge_work_total, edge_first, replayBase]
  have grid := gridTicks_formula 2 (m+3)
  rw [fixed] at grid
  have cost := edge_budgets outside
    (edge_prices (m := m) ((gridTicks_compact 2 (m+3)).symm.trans grid) base)
  let c := edgeTime m o g (replayBase m)
  have add (x : ℕ) : edgeTime m o (g+x) (replayBase m) = c + x := by
    unfold c edgeTime
    ac_rfl
  intro b k
  have small : k ≤ 11 := by unfold k; split <;> decide
  have expected : (c + i + k) % 2^w = low+k := by
    rw [Nat.add_mod, show (c+i) % 2^w = low from bits,
      Nat.mod_eq_of_lt (show k < 2^w by omega), Nat.mod_eq_of_lt (show low+k < 2^w by omega)]
  rw [from_budget cost, add, add]
  refine ⟨?_, ?_, expected⟩
  · exact interval (edge_inspection_limit _) fit small digits
  · rw [← expected, ← res, Nat.add_right_comm c _ k, Nat.add_right_comm c i k]
    exact ⟨Nat.ModEq.add_left_cancel' (c+k), Nat.ModEq.add_left (c+k)⟩

set_option exponentiation.threshold 3500 in
private theorem rows :
    Row 0 (edgeTime 0 4810 710165170465262000532056530098754 (replayBase 0)) 49 467048821110136 282483455509612 ∧
    Row 1 (edgeTime 1 9323 710165205647893852300841982062874 (replayBase 1)) 22 644843 3258275 ∧
    Row 2 (edgeTime 2 18074 710165240830526866069319012620044 (replayBase 2)) 22 972468 2130672 ∧
    Row 3 (edgeTime 3 34024 710165276013161041837506810872637 (replayBase 3)) 40 560276736376 800094047280 := by
  exact ⟨row (i := 319706316430859650156) edge_outside_prices.1 edge_fixed_3 edge_unit_price
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide),
    row (i := 319706326990010300323) edge_outside_prices.2.1 edge_fixed_4 edge_unit_price_4
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide),
    row (i := 319706337549161104112) edge_outside_prices.2.2.1 edge_fixed_5 edge_unit_price_5
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide),
    row (i := 319706348108312103984) edge_outside_prices.2.2.2 edge_fixed_6 edge_unit_price_6
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)⟩

/-- Discard the last 22 decimal digits. Both machines already agree
with their predictions on every remaining digit. -/
theorem edge_high_digits (b : Bool) :
    let k := if b then 11 else 0
    reading 0 b / 10^22 = (edgeTime 0 4810 710165170465262000532056530098754 (replayBase 0) + k) / 10^22 ∧
    reading 1 b / 10^22 = (edgeTime 1 9323 710165205647893852300841982062874 (replayBase 1) + k) / 10^22 ∧
    reading 2 b / 10^22 = (edgeTime 2 18074 710165240830526866069319012620044 (replayBase 2) + k) / 10^22 ∧
    reading 3 b / 10^22 = (edgeTime 3 34024 710165276013161041837506810872637 (replayBase 3) + k) / 10^22 :=
  ⟨(rows.1 b).1, (rows.2.1 b).1, (rows.2.2.1 b).1, (rows.2.2.2 b).1⟩

def LowReadings (b : ℕ → Bool) : Prop :=
  reading 0 (b 0) % 2^49 = 467048821110136 + (if b 0 then 11 else 0) ∧
  reading 1 (b 1) % 2^22 = 644843 + (if b 1 then 11 else 0) ∧
  reading 2 (b 2) % 2^22 = 972468 + (if b 2 then 11 else 0) ∧
  reading 3 (b 3) % 2^40 = 560276736376 + (if b 3 then 11 else 0)

theorem edge_readings_iff (b : ℕ → Bool) : LowReadings b ↔ GridResidues := by
  -- Normalize the label counts without evaluating any inspection sum.
  have h₀ := (rows.1 (b 0)).2.1
  have h₁ := (rows.2.1 (b 1)).2.1
  have h₂ := (rows.2.2.1 (b 2)).2.1
  have h₃ := (rows.2.2.2 (b 3)).2.1
  rw [show (0:ℕ)+3 = 3 by decide] at h₀
  rw [show (1:ℕ)+3 = 4 by decide] at h₁
  rw [show (2:ℕ)+3 = 5 by decide] at h₂
  rw [show (3:ℕ)+3 = 6 by decide] at h₃
  exact and_congr h₀ (and_congr h₁ (and_congr h₂ h₃))

/-- The test uses 133 bits of actual clock readings. The conclusion
fixes the exact cutoff for every output word and all fuel budgets. -/
theorem edge_clock_test (b : ℕ → Bool) : LowReadings b ↔
    EdgeBudgets 0 (edgeTime 0 4810 710165170465262000532056530098754 (replayBase 0)) ∧
    EdgeBudgets 1 (edgeTime 1 9323 710165205647893852300841982062874 (replayBase 1)) ∧
    EdgeBudgets 2 (edgeTime 2 18074 710165240830526866069319012620044 (replayBase 2)) ∧
    EdgeBudgets 3 (edgeTime 3 34024 710165276013161041837506810872637 (replayBase 3)) := by
  refine ⟨fun h => edge_budgets_of_windows ((edge_readings_iff b).mp h), ?_⟩
  rintro ⟨h₀,h₁,h₂,h₃⟩
  rw [LowReadings, from_budget h₀, from_budget h₁, from_budget h₂, from_budget h₃]
  exact ⟨(rows.1 (b 0)).2.2, (rows.2.1 (b 1)).2.2,
    (rows.2.2.1 (b 2)).2.2, (rows.2.2.2 (b 3)).2.2⟩

/-- The low words have lengths 49, 22, 22, 24. The remaining twelve
positions all belong to the same three-label reading as the first word. -/
def SplitReadings (b : ℕ → Bool) : Prop :=
  UpperSample (reading 0 (b 0) % 2^69) ∧
  reading 0 (b 0) % 2^49 = 467048821110136 + (if b 0 then 11 else 0) ∧
  reading 1 (b 1) % 2^22 = 644843 + (if b 1 then 11 else 0) ∧
  reading 2 (b 2) % 2^22 = 972468 + (if b 2 then 11 else 0) ∧
  reading 3 (b 3) % 2^24 = 1608056 + (if b 3 then 11 else 0)

set_option exponentiation.threshold 3500 in
/-- Test 129 selected bits, with an independent choice of controller
at each size. This equivalence does not assert any observed reading. -/
theorem edge_split_clock_test (b : ℕ → Bool) : SplitReadings b ↔
    EdgeBudgets 0 (edgeTime 0 4810 710165170465262000532056530098754 (replayBase 0)) ∧
    EdgeBudgets 1 (edgeTime 1 9323 710165205647893852300841982062874 (replayBase 1)) ∧
    EdgeBudgets 2 (edgeTime 2 18074 710165240830526866069319012620044 (replayBase 2)) ∧
    EdgeBudgets 3 (edgeTime 3 34024 710165276013161041837506810872637 (replayBase 3)) := by
  let k := if b 0 then 11 else 0
  have hk : k ≤ 11 := by unfold k; split <;> decide
  have upper : reading 0 (b 0) % 2^69 =
      (575682377083207414028 + Layout.gridInspections 2 3 + k) % 2^69 := by
    rw [from_budget three_budgets]
    have fixed : Nat.ModEq (2^69) threeFixed 575682377083207414028 := by
      change threeFixed % 2^69 = 575682377083207414028 % 2^69
      decide +kernel
    exact (fixed.add_right (Layout.gridInspections 2 3)).add_right k
  have six : Row 3 (edgeTime 3 34024 710165276013161041837506810872637 (replayBase 3))
      24 1608056 5393456 :=
    row (i := 319706348108312103984) edge_outside_prices.2.2.2 edge_fixed_6 edge_unit_price_6
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide)
  rw [← edge_clock_test b, edge_readings_iff, edge_split_windows k hk]
  unfold SplitReadings
  rw [upper]
  have h₀ := (rows.1 (b 0)).2.1
  have h₁ := (rows.2.1 (b 1)).2.1
  have h₂ := (rows.2.2.1 (b 2)).2.1
  have h₃ := (six (b 3)).2.1
  rw [show (0:ℕ)+3 = 3 by decide] at h₀
  rw [show (1:ℕ)+3 = 4 by decide] at h₁
  rw [show (2:ℕ)+3 = 5 by decide] at h₂
  rw [show (3:ℕ)+3 = 6 by decide] at h₃
  exact and_congr Iff.rfl (and_congr h₀ (and_congr h₁ (and_congr h₂ h₃)))

end HasseCounting.Stack.SampleSweep.Segment
