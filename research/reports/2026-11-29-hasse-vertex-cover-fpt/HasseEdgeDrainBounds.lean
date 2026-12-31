import HasseEdgeSigns

/-! At most six rows occur in each determinant, including any appended
row. The test at width parameter 320 therefore fits all inputs up to
six labels with a two-label core. Count extensions of negative words
exactly and bound only the remaining 321 bits per test. -/
namespace HasseCounting.Stack
open Grid Minor Odometer
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 400

private theorem partition_length (w : List ℕ) (o m : ℕ) :
    (picks w o m).length + (skips w o m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [picks_succ, skips_succ, List.length_append, List.length_append]
    split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

private theorem edge_entries {t : ℕ} (ht : t ≤ 60555271) :
    ∀ q < 6, ∀ p < 10, |pt (acceptZ 2) powerZ t q p| ≤ ((1 + 60555271 * 6^10 : ℕ) : ℤ) := by
  intro q hq p hp
  have mul := mul_le_mul (show (t : ℤ) ≤ ((60555271 : ℕ) : ℤ) by exact_mod_cast ht)
    (powerZ_abs hq hp) (abs_nonneg _) (by positivity)
  unfold pt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)]
  push_cast at mul ⊢
  exact add_le_add (acceptZ_abs 2 q p) mul

private theorem short_word (xs : List ℤ) :
    xs.length ≤ (xs.map (inspection 320)).sum ∧
      (xs.map (inspection 320)).sum ≤ 321 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have count := List.count_le_length (a := true) (l := enc (320+1) x)
    rw [enc_length] at count
    have cost : 1 ≤ inspection 320 x ∧ inspection 320 x ≤ 321 := by
      unfold inspection bad
      split <;> constructor <;> omega
    rw [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem edge_short_point (t : ℕ) :
    edgeVisits 1 (fun _ => 1) ≤ edgeVisits t (inspection 320) ∧
      edgeVisits t (inspection 320) ≤ 321 * edgeVisits 1 (fun _ => 1) := by
  have bounds (w : List ℕ) :
      let count := ((roundValues (pt (acceptZ 2) powerZ 1) 10 6 w).map (fun _ => (1 : ℕ))).sum
      let cost := ((roundValues (pt (acceptZ 2) powerZ t) 10 6 w).map (inspection 320)).sum
      count ≤ cost ∧ cost ≤ 321 * count := by
    have size : (roundValues (pt (acceptZ 2) powerZ 1) 10 6 w).length =
        (roundValues (pt (acceptZ 2) powerZ t) 10 6 w).length := by
      simp only [roundValues]
      split_ifs <;> simp
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one, size]
    exact short_word (roundValues (pt (acceptZ 2) powerZ t) 10 6 w)
  rw [edgeVisits, edgeVisits, visitsSum, visitsSum]
  -- Name the range size. A literal 2^16 lets the elaborator unfold the range.
  obtain ⟨N, size⟩ : ∃ N, 2^(10+6) = N := ⟨_, rfl⟩
  rw [size]
  rw [Finset.mul_sum]
  have mask (j : ℕ) := bounds (unrank 2 (10+6) (N-1-j))
  exact ⟨Finset.sum_le_sum fun j _ => (mask j).1, Finset.sum_le_sum fun j _ => (mask j).2⟩

theorem edge_word_range {t : ℕ} (ht : t ≤ 60555271) (w : List ℕ) :
    ∀ x ∈ roundValues (pt (acceptZ 2) powerZ t) 10 6 w,
      -(2:ℤ)^320 ≤ x ∧ x < (2:ℤ)^320 := by
  refine roundValues_range_of_size (u := 5) (edge_entries ht) (by decide) (by decide) w ?_
  intro same
  have partition := partition_length w 10 6
  refine ⟨by omega, fun k hk => ?_⟩
  have nonempty : (skips w 10 6).length ≠ 0 := by
    intro eq
    rw [List.length_eq_zero_iff.mp eq] at hk
    simp at hk
  omega

private theorem edge_short (t : ℕ) (ht : t ≤ 60555271) (d : ℕ) :
    edgeVisits t (inspection (320+d)) =
      d * edgeVisits t negative + edgeVisits t (inspection 320) := by
  rw [Nat.add_comm (d * _)]
  unfold edgeVisits
  exact visitsSum_widen_of_range (edge_word_range ht) d

/-- Exact contribution of the replicated sign bits, leaving a fixed
321-bit inspection sum, including zero pushes and drains. -/
theorem edge_drain_split (s : EdgeSigns) (n : ℕ) (hn : n ≤ 6) :
    Layout.gridInspections 2 n =
      (Layout.width 2 n - 320) * (7926 * Layout.points 2 n + 1075) +
        Layout.gridVisits 2 n (inspection 320) := by
  have width : 320 + (Layout.width 2 n - 320) = Layout.width 2 n := by
    have hw : 320 ≤ Layout.width 2 n := by
      change 320 ≤ 11 * (6*11 + (Layout.points 2 n + 11))
      omega
    omega
  rw [← s.negatives n]
  unfold Layout.gridInspections Layout.gridVisits
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have inGrid := Finset.mem_range.mp hj
  change j < n+1+60555264 at inGrid
  have h := edge_short (j+1) (by omega) (Layout.width 2 n - 320)
  rw [width] at h
  exact h

/-- Bounds for the whole grid. The number of determinant tests is
independent of the point. The negative count need only be known once. -/
theorem edge_drain_bounds (s : EdgeSigns) (count : edgeVisits 1 (fun _ => 1) = 26025)
    (n : ℕ) (hn : n ≤ 6) :
    (Layout.width 2 n - 320) * (7926 * Layout.points 2 n + 1075) +
      Layout.points 2 n * 26025 ≤ Layout.gridInspections 2 n ∧
    Layout.gridInspections 2 n ≤ (Layout.width 2 n - 320) * (7926 * Layout.points 2 n + 1075) +
      Layout.points 2 n * (321 * 26025) := by
  have bounds (j : ℕ) : 26025 ≤ edgeVisits (j+1) (inspection 320) ∧
      edgeVisits (j+1) (inspection 320) ≤ 321 * 26025 := by
    rw [← count]
    exact edge_short_point (j+1)
  have lo := Finset.sum_le_sum (s := Finset.range (Layout.points 2 n))
    (fun j _ => (bounds j).1)
  have hi := Finset.sum_le_sum (s := Finset.range (Layout.points 2 n))
    (fun j _ => (bounds j).2)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at lo hi
  rw [edge_drain_split s n hn]
  exact ⟨Nat.add_le_add le_rfl lo, Nat.add_le_add le_rfl hi⟩

end HasseCounting.Stack
