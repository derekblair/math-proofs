import HasseEdgeSigns
import HasseEdgeReject

/-! Identify the actual filter, including its word-width condition.
For a two-label core the finite sign certificate leaves 2, …, G. -/
namespace HasseCounting.Stack
open Grid Minor
set_option maxHeartbeats 1500000

private theorem bad_visit {W : ℕ} {x : ℤ} (lo : -2^W ≤ x) (hi : x < 2^W) :
    bad W x = zeroVisit x := by
  by_cases hx : x = 0
  · subst x
    have h : (enc (W+1) 0).count true = 0 := List.count_eq_zero.mpr (by simp [Arith.enc_zero])
    simp [zeroVisit, bad, h]
  rw [(bad_eq_zero_iff lo hi).mpr hx, zeroVisit, ite_eq_right hx]

/-- Count zeros on the integer table without allocating any padded words. -/
theorem edge_failures (n t : ℕ) (ht : t ≤ Layout.points 2 n) :
    minorsBad (Layout.width 2 n) (pt (acceptZ 2) powerZ t) 10 6 = edgeVisits t zeroVisit := by
  let E := 1 + Layout.points 2 n * 6^10
  have hw : (10+1).factorial * E^(10+1) < 2^(Layout.width 2 n) := Layout.width_ok 2 n
  have bound : ∀ q < 6, ∀ p < 10, |pt (acceptZ 2) powerZ t q p| ≤ (E : ℤ) := by
    intro q hq p hp
    have mul := mul_le_mul (show (t : ℤ) ≤ (Layout.points 2 n : ℤ) by exact_mod_cast ht)
      (powerZ_abs hq hp) (abs_nonneg _) (by positivity)
    unfold pt
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)]
    unfold E
    push_cast at mul ⊢
    exact add_le_add (acceptZ_abs 2 q p) mul
  rw [← visitsSum_bad, edgeVisits]
  unfold visitsSum
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (fun xs : List ℕ => xs.sum) ?_
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨lo, hi⟩ := roundValues_range (E := E) bound (by unfold E; omega) hw _ x hx
  exact bad_visit lo hi

/-- The bit at index j tests point j+1 at the computed grid width. -/
theorem edge_filter (n j : ℕ) (hj : j < Layout.points 2 n) :
    minorsBad (Layout.width 2 n) (pt (acceptZ 2) powerZ (j+1)) 10 6 = 0 ↔ j ≠ 0 := by
  cases j with
  | zero => simp [edge_reject_one]
  | succ j =>
    rw [edge_failures n _ hj, edge_pass.zeros (t := j+1+1) (by omega)]
    simp

namespace Reader

theorem edge_nodes (n : ℕ) :
    tableNodes 2 n = (List.range (n+60555264)).map (· + 2) := by
  have mask :
      ((List.range (Layout.points 2 n)).filter fun j =>
        decide (minorsBad (Layout.width 2 n) (pt (acceptZ 2) powerZ (j+1)) 10 6 = 0)) =
      ((List.range (Layout.points 2 n)).filter fun j => decide (j ≠ 0)) := by
    refine List.filter_congr fun j hj => ?_
    exact decide_eq_decide.mpr (edge_filter n j (List.mem_range.mp hj))
  have rest (k : ℕ) :
      ((List.range (k+1)).filter fun j => decide (j ≠ 0)) = (List.range k).map Nat.succ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ (k+1), List.filter_append, ih, List.range_succ k, List.map_append]
      simp
  have size : Layout.points 2 n = n+60555264+1 := by
    change n+1+60555264 = _
    omega
  change (((List.range (Layout.points 2 n)).filter fun j =>
    decide (minorsBad (Layout.width 2 n) (pt (acceptZ 2) powerZ (j+1)) 10 6 = 0)).map
      (· + 1)) = _
  rw [mask, size, rest, List.map_map] <;> rfl

/-- The actual point reader has this interval on every input whose
greedy core has two labels, independently of its census. -/
theorem mem_retained_two (I : HasseVertexCoverFPT.Input) (hc : (Exec.core I).length = 2) (t : ℕ) :
    t ∈ retained I ↔ 2 ≤ t ∧ t ≤ I.n + 60555265 := by
  rw [← tableNodes_eq I, hc, edge_nodes]
  constructor
  · intro ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hj
    omega
  · rintro ⟨lo,hi⟩
    exact List.mem_map.mpr ⟨t-2, List.mem_range.mpr (by omega), Nat.sub_add_cancel lo⟩

theorem edge_node_count (n : ℕ) :
    (tableNodes 2 n).length = n+60555264 := by
  rw [edge_nodes, List.length_map, List.length_range]

theorem edge_node_sum (n : ℕ) :
    (tableNodes 2 n).sum = (n+60555264)*(n+60555267)/2 := by
  have twice (k : ℕ) : 2 * ((List.range k).map (· + 2)).sum = k*(k+3) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Nat.mul_add, ih]
      ring
  rw [edge_nodes]
  have h := twice (n+60555264)
  rw [Nat.add_assoc n 60555264 3] at h
  omega

end Reader
end HasseCounting.Stack
