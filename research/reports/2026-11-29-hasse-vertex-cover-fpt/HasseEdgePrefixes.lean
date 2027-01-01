import HasseEdgePredictions
import HasseEdgeWindows

/-! Consequences independent of the value of the remaining inspection
sum. The two literal clocks have the predicted leading digits and
exactly the predicted increments. These are statements about their
return values, without executing the interpolation. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000

theorem edge_clocks {m p : ℕ} (h : EdgeBudgets m p) :
    (pairedLiteral (oneEdge m)).result.last = p ∧
    (adaptiveLiteral (oneEdge m)).result.last = p+11 := by
  rw [paired_time, adaptive_time]
  have cuts (fuel : ℕ) :
      (pairedTicks (oneEdge m) ≤ fuel ↔ p ≤ fuel) ∧
      (adaptiveTicks (oneEdge m) ≤ fuel ↔ p+11 ≤ fuel) := by
    simpa [paired_budget, adaptive_budget] using
      h fuel (encodeCount (count (oneEdge m)))
  exact ⟨le_antisymm ((cuts _).1.mpr le_rfl) ((cuts _).1.mp le_rfl),
    le_antisymm ((cuts _).2.mpr le_rfl) ((cuts _).2.mp le_rfl)⟩

/-- The decimal quotient drops just the last d digits. -/
def Leading (m p d : ℕ) : Prop :=
  (pairedLiteral (oneEdge m)).result.last / 10^d = p / 10^d ∧
  (adaptiveLiteral (oneEdge m)).result.last / 10^d = (p+11) / 10^d

theorem leading_of_bounds {m p d a b : ℕ} (bounds : a ≤ edgeTail ∧ edgeTail ≤ b)
    (h : EdgeBudgets m (edgeAdjusted p))
    (low : (p / 10^d) * 10^d ≤ p - 189863551316776 + a)
    (high : p - 189863551316776 + b + 11 < (p / 10^d + 1) * 10^d)
    (same : (p+11) / 10^d = p / 10^d) : Leading m p d := by
  have inside (x : ℕ) (lower : p - 189863551316776 + a ≤ x)
      (upper : x ≤ p - 189863551316776 + b + 11) :
      x / 10^d = p / 10^d := by
    have pos : 0 < (10:ℕ)^d := by positivity
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr (upper.trans_lt high)))
      ((Nat.le_div_iff_mul_le pos).mpr (low.trans lower))
  obtain ⟨c, e⟩ := edge_clocks h
  rw [Leading, c, e, same, edgeAdjusted]
  exact ⟨inside _ (by omega) (by omega), inside _ (by omega) (by omega)⟩

theorem edge_leading :
    Leading 0 edgePaired3 16 ∧ Leading 1 edgePaired4 15 ∧
    Leading 2 edgePaired5 15 ∧ Leading 3 edgePaired6 16 := by
  exact ⟨leading_of_bounds edge_tail_bounds edge_prediction_3 (by decide) (by decide) (by decide),
    leading_of_bounds edge_tail_bounds edge_prediction_4 (by decide) (by decide) (by decide),
    leading_of_bounds edge_tail_bounds edge_prediction_5 (by decide) (by decide) (by decide),
    leading_of_bounds edge_tail_bounds edge_prediction_6 (by decide) (by decide) (by decide)⟩

def Increase (m p q : ℕ) : Prop :=
  (pairedLiteral (oneEdge (m+1))).result.last - (pairedLiteral (oneEdge m)).result.last =
    q - p ∧
  (adaptiveLiteral (oneEdge (m+1))).result.last - (adaptiveLiteral (oneEdge m)).result.last =
    q - p

private theorem increase {m p q : ℕ} (a : EdgeBudgets m (edgeAdjusted p))
    (b : EdgeBudgets (m+1) (edgeAdjusted q)) (hp : 189863551316776 ≤ p)
    (hq : 189863551316776 ≤ q) : Increase m p q := by
  obtain ⟨ap, aa⟩ := edge_clocks a
  obtain ⟨bp, ba⟩ := edge_clocks b
  rw [Increase, ap, aa, bp, ba, edgeAdjusted, edgeAdjusted]
  omega

theorem edge_increases :
    Increase 0 edgePaired3 edgePaired4 ∧ Increase 1 edgePaired4 edgePaired5 ∧
    Increase 2 edgePaired5 edgePaired6 :=
  ⟨increase edge_prediction_3 edge_prediction_4 (by decide) (by decide),
   increase edge_prediction_4 edge_prediction_5 (by decide) (by decide),
   increase edge_prediction_5 edge_prediction_6 (by decide) (by decide)⟩

/-- The only remaining numerical equality for all eight full cutoffs. -/
theorem edge_absolute_predictions (rest : edgeRemainder = 186901709434827) :
    EdgeBudgets 0 edgePaired3 ∧ EdgeBudgets 1 edgePaired4 ∧
    EdgeBudgets 2 edgePaired5 ∧ EdgeBudgets 3 edgePaired6 := by
  have tail : edgeTail = 189863551316776 := by rewrite [edge_tail_split, rest]; rfl
  have restore {m p : ℕ} (h : EdgeBudgets m (edgeAdjusted p)) (hp : 189863551316776 ≤ p) :
      EdgeBudgets m p := by
    rwa [edgeAdjusted, tail, Nat.sub_add_cancel hp] at h
  exact ⟨restore edge_prediction_3 (by decide), restore edge_prediction_4 (by decide),
    restore edge_prediction_5 (by decide), restore edge_prediction_6 (by decide)⟩

/- A residue can identify the prediction even when the whole interval is
longer than the modulus. Only the two distances from the prediction matter. -/
private theorem residue_window {x y d : ℕ} (lo : x < y+d) (hi : y < x+d) :
    x % d = y % d ↔ x = y := by
  have side (a b : ℕ) (lt : b < a+d) (same : a % d = b % d) : b ≤ a := by
    have ha := Nat.mod_add_div a d
    have hb := Nat.mod_add_div b d
    have le : b / d ≤ a / d := by
      by_contra h
      have step := Nat.mul_le_mul_left d (Nat.succ_le_of_lt (lt_of_not_ge h))
      rw [Nat.mul_succ] at step
      omega
    have step := Nat.mul_le_mul_left d le
    omega
  exact ⟨fun h => le_antisymm (side y x lo h.symm) (side x y hi h),
    fun h => congrArg (fun z => z % d) h⟩

/-- Either observation alone is equivalent to the common missing equality. -/
def EdgeResidues (m p d : ℕ) : Prop :=
  ((pairedLiteral (oneEdge m)).result.last % d = p % d ↔ edgeRemainder = 186901709434827) ∧
  ((adaptiveLiteral (oneEdge m)).result.last % d = (p+11) % d ↔ edgeRemainder = 186901709434827)

theorem edge_residues_of_bounds {a b d : ℕ} (bounds : a ≤ edgeTail ∧ edgeTail ≤ b)
    (lo : b < 189863551316776 + d) (hi : 189863551316776 < a + d) :
    EdgeResidues 0 edgePaired3 d ∧ EdgeResidues 1 edgePaired4 d ∧
    EdgeResidues 2 edgePaired5 d ∧ EdgeResidues 3 edgePaired6 d := by
  have one {m p : ℕ} (h : EdgeBudgets m (edgeAdjusted p)) (hp : 189863551316776 ≤ p) :
      EdgeResidues m p d := by
    have shifted (k : ℕ) :
        (edgeAdjusted p + k) % d = (p+k) % d ↔ edgeRemainder = 186901709434827 := by
      unfold edgeAdjusted
      have left : p - 189863551316776 + edgeTail + k < p + k + d := by omega
      have right : p + k < p - 189863551316776 + edgeTail + k + d := by omega
      rw [residue_window left right, edge_tail_split]
      omega
    obtain ⟨paired, adaptive⟩ := edge_clocks h
    rw [EdgeResidues, paired, adaptive]
    have base := shifted 0
    rewrite [Nat.add_zero, Nat.add_zero] at base
    exact ⟨base, shifted 11⟩
  exact ⟨one edge_prediction_3 (by decide), one edge_prediction_4 (by decide),
    one edge_prediction_5 (by decide), one edge_prediction_6 (by decide)⟩

/-- The visit count suffices here. No tail table is needed. -/
theorem edge_residues_49 :
    EdgeResidues 0 edgePaired3 (2^49) ∧ EdgeResidues 1 edgePaired4 (2^49) ∧
    EdgeResidues 2 edgePaired5 (2^49) ∧ EdgeResidues 3 edgePaired6 (2^49) :=
  edge_residues_of_bounds edge_tail_bounds (by decide) (by decide)

/- Each of the 22,791 visits with at most four selected columns
uses an ordinary or augmented determinant of order at most five.
The top 54 bits at these visits only extend the sign. -/
open Minor Grid Odometer

private def longVisits (P : ℕ → ℕ → ℤ) (w : List ℕ) : ℕ :=
  if (picks w 0 10).length ≤ 4 then 0 else (roundValues P 10 6 w).length

private def longRows (d : ℕ) (v : List ℕ) : ℕ :=
  if d ≤ 4 then 0 else if d = (picks v 0 6).length then
    (if d = 0 then 0 else 1) + (skips v 0 6).length
  else 0

private def byColumns := [0,0,0,0,0,12,1,0,0,0,0]

private theorem long_rows (d : Fin 11) :
    (∑ q ∈ Finset.range 64, longRows d.val (unrank 2 6 q)) = byColumns.getD d.val 0 := by
  rewrite [← sum_range_list]
  fin_cases d <;> decide +kernel

private theorem long_mask (P : ℕ → ℕ → ℤ) {u : List ℕ} (hu : u.length = 10)
    (v : List ℕ) : longVisits P (u ++ v) = longRows (picks u 0 10).length v := by
  by_cases h : (picks u 0 10).length ≤ 4
  · simp only [longVisits, Fixed.col_mask hu, longRows, ite_eq_left h]
  simp only [longVisits, roundValues, longRows, Fixed.col_mask hu, Fixed.row_mask hu,
    Fixed.free_mask hu, List.length_eq_zero_iff, ite_eq_right h]
  split_ifs <;> simp only [List.length_append, List.length_map, List.length_singleton,
    List.length_nil]

set_option maxHeartbeats 16000000 in
private theorem long_count (P : ℕ → ℕ → ℤ) :
    (∑ j ∈ Finset.range (2^(10+6)), longVisits P (unrank 2 (10+6) (2^(10+6)-1-j))) =
      3234 := by
  obtain ⟨N, size⟩ : ∃ N, 2^(10+6) = N := ⟨_, rfl⟩
  rw [size, Finset.sum_range_reflect (fun j => longVisits P (unrank 2 (10+6) j)) N,
    ← size, Fixed.mask_sum (longVisits P)]
  have one (p : ℕ) : (∑ q ∈ Finset.range 64,
      longVisits P (unrank 2 10 p ++ unrank 2 6 q)) =
      byColumns.getD (picks (unrank 2 10 p) 0 10).length 0 := by
    simp only [long_mask P (length_unrank 2 10 p)]
    exact long_rows ⟨(picks (unrank 2 10 p) 0 10).length,
      Nat.lt_succ_of_le (length_picks_le _ _ _)⟩
  rewrite [Finset.sum_congr rfl (fun p _ => one p), ← sum_range_list]
  decide +kernel

private theorem cost_cap (W : ℕ) (hw : 1 ≤ W) (x : ℤ) :
    inspection W x ≤ W+1 := by
  have count := List.count_le_length (a := true) (l := enc (W+1) x)
  rw [enc_length] at count
  unfold inspection bad
  split <;> omega

private theorem cost_list (xs : List ℤ) (e : ℕ)
    (fit : e = 0 → ∀ x ∈ xs, -(2:ℤ)^266 ≤ x ∧ x < 2^266) :
    (xs.map (inspection 320)).sum ≤ 267 * xs.length +
      54 * ((xs.map negative).sum + e * xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have step := ih (fun h y hy => fit h y (List.mem_cons_of_mem _ hy))
    have one : inspection 320 x ≤ 267 + 54 * (negative x + e) := by
      by_cases h : e = 0
      · obtain ⟨lo, hi⟩ := fit h x List.mem_cons_self
        have widen := inspection_widen lo hi 54
        change inspection 320 x = inspection 266 x + 54 * negative x at widen
        have := cost_cap 266 (by decide) x
        omega
      · have := cost_cap 320 (by decide) x
        omega
    simp only [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    omega

private theorem order_point (t : ℕ) (ht : t ≤ 60555268) :
    edgeVisits t (inspection 320) ≤
      267 * 26025 + 54 * (edgeVisits t negative + 3234) := by
  let P := pt (acceptZ 2) powerZ t
  have entries : ∀ q < 6, ∀ p < 10, |P q p| ≤ ((1 + 60555268 * 6^10 : ℕ) : ℤ) := by
    intro q hq p hp
    have mul := mul_le_mul (show (t : ℤ) ≤ ((60555268 : ℕ) : ℤ) by exact_mod_cast ht)
      (powerZ_abs hq hp) (abs_nonneg _) (by positivity)
    unfold P pt
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)]
    push_cast at mul ⊢
    exact add_le_add (acceptZ_abs 2 q p) mul
  have mask (w : List ℕ) :
      ((roundValues P 10 6 w).map (inspection 320)).sum ≤
        267 * ((roundValues P 10 6 w).map (fun _ => (1:ℕ))).sum +
        54 * (((roundValues P 10 6 w).map negative).sum + longVisits P w) := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one]
    by_cases small : (picks w 0 10).length ≤ 4
    · rw [longVisits, ite_eq_left small]
      have h := cost_list (roundValues P 10 6 w) 0 (fun _ =>
        roundValues_range_of_size (u := 4) (W := 266) entries (by decide) (by decide) w
          (fun _ => ⟨by omega, fun _ _ => by omega⟩))
      simpa only [Nat.zero_mul] using h
    · rw [longVisits, ite_eq_right small]
      simpa only [Nat.one_mul] using
        cost_list (roundValues P 10 6 w) 1 (fun h => False.elim (by omega))
  rw [← Fixed.visits_per_point t, ← long_count P]
  obtain ⟨N, size⟩ : ∃ N, 2^(10+6) = N := ⟨_, rfl⟩
  rw [edgeVisits, edgeVisits, edgeVisits, visitsSum, visitsSum, visitsSum, size,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => mask (unrank 2 (10+6) (N-1-j))

/-- Use all the negatives of the first grid as an upper bound for
those on its retained points. This needs no tail rows. -/
theorem edge_tail_by_order : edgeTail ≤ 457271896512159 := by
  have go (n : ℕ) (size : n = 60555267)
      (neg : (∑ j ∈ Finset.range (n+1), edgeVisits (j+1) negative) = 479961055243) :
      (∑ i ∈ Finset.range n, edgeVisits (i+2) (inspection 320)) ≤ 457271896512159 := by
    rewrite [Finset.sum_range_succ'] at neg
    have count : (∑ i ∈ Finset.range n, edgeVisits (i+2) negative) ≤ 479961055243 :=
      (Nat.le_add_right _ (edgeVisits (0+1) negative)).trans_eq neg
    have point (i : ℕ) (hi : i ∈ Finset.range n) :=
      order_point (i+2) (by have := Finset.mem_range.mp hi; omega)
    have bound := Finset.sum_le_sum point
    rewrite [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      smul_eq_mul] at bound
    exact bound.trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_left 54 (Nat.add_le_add_right count (n * 3234))) (n * (267 * 26025))).trans
      (by rewrite [size]; exact Nat.le_refl _))
  have neg := Residue.edge_signs.negatives 3
  change (∑ j ∈ Finset.range (60555267+1), edgeVisits (j+1) negative) = 479961055243 at neg
  exact go 60555267 rfl neg

theorem edge_residues_48 :
    EdgeResidues 0 edgePaired3 (2^48) ∧ EdgeResidues 1 edgePaired4 (2^48) ∧
    EdgeResidues 2 edgePaired5 (2^48) ∧ EdgeResidues 3 edgePaired6 (2^48) :=
  edge_residues_of_bounds ⟨edge_tail_bounds.1, edge_tail_by_order⟩ (by decide) (by decide)

/-- After the visit reduction the four grid tests all measure the same
remaining sum. This direction needs neither tails nor slice counts. -/
theorem edge_windows_iff : GridResidues ↔ edgeRemainder = 186901709434827 := by
  rw [edge_grid_windows, edge_grid_3, edge_grid_4, edge_grid_5, edge_grid_6, edge_tail_split]
  omega

/-- The first inspection residue now implies the other three. -/
theorem edge_first_window :
    Layout.gridInspections 2 3 % 2^49 = 282483455509612 ↔ GridResidues := by
  refine ⟨fun h => edge_windows_iff.mpr ?_, fun h => h.1⟩
  have bounds := edge_tail_bounds
  rw [edge_inspections_3] at h
  have decomp := Nat.mod_add_div (319706126567308333380 + edgeTail) (2^49)
  rw [h] at decomp
  rw [edge_tail_split] at bounds decomp
  omega

end HasseCounting.Stack.SampleSweep.Segment
