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
    exact ⟨shifted 0, shifted 11⟩
  exact ⟨one edge_prediction_3 (by decide), one edge_prediction_4 (by decide),
    one edge_prediction_5 (by decide), one edge_prediction_6 (by decide)⟩

/-- The visit count suffices here. No tail table is needed. -/
theorem edge_residues_49 :
    EdgeResidues 0 edgePaired3 (2^49) ∧ EdgeResidues 1 edgePaired4 (2^49) ∧
    EdgeResidues 2 edgePaired5 (2^49) ∧ EdgeResidues 3 edgePaired6 (2^49) :=
  edge_residues_of_bounds edge_tail_bounds (by decide) (by decide)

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
