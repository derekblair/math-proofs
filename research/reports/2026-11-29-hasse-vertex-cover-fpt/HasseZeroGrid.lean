import HasseGridPairs
import HasseReconstructionTime

/-! With one type the inactive alphabet is empty. Of the four row masks
only the empty one reaches the tests. Appending either row gives [1]. -/
namespace HasseCounting.Stack
open HasseVertexCoverFPT
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Minor

theorem visits_zero_cols (P : ℕ → ℕ → ℤ) (f : ℤ → ℕ) :
    visitsSum P 0 2 f = f 1 + f 1 := by
  have aug (k : ℕ) :
      (Matrix.of fun i j : Fin 1 => augSub P [] [] k i j).det = 1 := by
    rw [Matrix.det_fin_one] <;> rfl
  unfold visitsSum
  rw [← sum_range_list]
  change [0, 0, 0, ([(Matrix.of fun i j : Fin 1 => augSub P [] [] 0 i j).det,
    (Matrix.of fun i j : Fin 1 => augSub P [] [] 1 i j).det].map f).sum].sum = _
  rw [aug, aug]
  simp

theorem zero_cols_pass (P : ℕ → ℕ → ℤ) (W : ℕ) (pos : 0 < W) :
    minorsBad W P 0 2 = 0 := by
  have hi : (1 : ℤ) < 2^W := by
    simpa only [pow_zero] using pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) pos
  have one := (bad_eq_zero_iff (W := W) (x := 1) (by omega) hi).mpr (by decide)
  rw [← visitsSum_bad, visits_zero_cols, one, Nat.zero_add]

private theorem compact_one (W : ℕ) : compactInspection W 1 = 1 := by
  have digits : Nat.digits 2 1 = [1] := by
    simpa using Nat.digits_add 2 (by decide) _ _ (by decide : 1 < 2)
      (by decide : 1 ≠ 0 ∨ (0 : ℕ) ≠ 0)
  change ones 1 = 1
  rw [ones, encodeCount, digits] <;> rfl

theorem zero_grid_visits (n : ℕ) :
    Layout.gridVisits 0 n (compactInspection (Layout.width 0 n)) =
      Layout.points 0 n * 2 := by
  unfold Layout.gridVisits
  simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, visits_zero_cols, compact_one, Finset.sum_const,
    Finset.card_range, smul_eq_mul] <;> rfl

end Minor

namespace Reader

theorem zero_nodes (n : ℕ) :
    tableNodes 0 n = (List.range (Layout.points 0 n)).map (· + 1) := by
  have pos : 0 < Layout.width 0 n := by
    change 0 < 1 * (2 * 1 + (Layout.points 0 n + 1))
    omega
  simp [tableNodes, kept, types, Minor.zero_cols_pass _ _ pos]

theorem zero_node_count (n : ℕ) : (tableNodes 0 n).length = Layout.points 0 n := by
  rw [zero_nodes, List.length_map, List.length_range]

theorem zero_node_sum (n : ℕ) :
    (tableNodes 0 n).sum = Layout.points 0 n * (Layout.points 0 n + 1) / 2 := by
  have twice (g : ℕ) : 2 * ((List.range g).map (· + 1)).sum = g * (g+1) := by
    induction g with
    | zero => simp
    | succ g ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Nat.mul_add, ih]
      ring
  rw [zero_nodes]
  have := twice (Layout.points 0 n)
  omega

end Reader
end HasseCounting.Stack
