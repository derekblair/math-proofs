import HasseAdaptiveClock
import HasseMachineDegree

/-! Reduce the predicted family to one tuple, independently of the
number of isolated labels. The grid and recursive arithmetic remain. -/
namespace HasseCounting.Stack.SampleSweep.Segment
open HasseVertexCoverFPT Odometer
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem small_scan {n : ℕ} (l : List (Fin n × Fin n))
    (onlyEdge : ∀ p ∈ l, p.1.val = 0 ∧ p.2.val = 1) :
    ∀ i ∈ scanEdges l, i.val ≤ 1 := by
  induction l with
  | nil => simp [scanEdges]
  | cons p l ih =>
    have old := ih (fun q h => onlyEdge q (List.mem_cons_of_mem _ h))
    have first := onlyEdge p List.mem_cons_self
    change ∀ i ∈ addPair p (scanEdges l), i.val ≤ 1
    unfold addPair
    split
    · exact old
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact first.1.le.trans (by decide)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact first.2.le
    exact old i hi

private theorem two_entries {α : Type} (l : List α) (h : l.length = 2) :
    ∃ x y, l = [x,y] := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      have e : ys.length = 0 := by simp only [List.length_cons] at h; omega
      exact ⟨x,y,by rw [List.length_eq_zero_iff.mp e]⟩

theorem edge_core (m : ℕ) :
    Exec.core (oneEdge m) =
      [⟨⟨0, by change 0 < m+3; omega⟩⟩, ⟨⟨1, by change 1 < m+3; omega⟩⟩] := by
  have size : (Exec.core (oneEdge m)).length = 2 := by
    have upper : (Exec.core (oneEdge m)).length ≤ 2*1 := by
      rw [(Exec.core_perm _).length_eq, Finset.length_toList]
      exact chosen_le (oneEdge_cover m).1
    obtain ⟨k, eq⟩ := core_pairs (oneEdge m)
    have pos := (oneEdge_proper m).1
    omega
  have small : ∀ v ∈ Exec.core (oneEdge m), v.id.val ≤ 1 := by
    intro v hv
    rw [Exec.core] at hv
    obtain ⟨i, mem, rfl⟩ := List.mem_map.mp hv
    have sel : i ∈ selected (oneEdge m) := of_decide_eq_true (List.mem_filter.mp mem).2
    refine small_scan (edgeList (oneEdge m)) ?_ i sel
    intro p hp
    have h := ((edge_list (oneEdge m) p).mp hp).1
    change decide (p.1.val = 0 ∧ p.2.val = 1) = true at h
    exact of_decide_eq_true h
  have inc : (ids (Exec.core (oneEdge m))).Pairwise (· < ·) := by
    rw [Cover.ids_core]
    exact List.pairwise_lt_range.filter _
  obtain ⟨⟨x⟩,⟨y⟩,eq⟩ := two_entries _ size
  rw [eq] at inc small ⊢
  simp only [ids, List.map_cons, List.map_nil] at inc
  have xy : x.val < y.val := (List.pairwise_cons.mp inc).1 y.val List.mem_cons_self
  have upper : y.val ≤ 1 := small ⟨y⟩ (by simp)
  have ex : x = ⟨0, by change 0 < m+3; omega⟩ := Fin.ext (by change x.val = 0; omega)
  have ey : y = ⟨1, by change 1 < m+3; omega⟩ := Fin.ext (by change y.val = 1; omega)
  rw [ex,ey]

theorem edge_indices (m : ℕ) : Loop.indices (oneEdge m) = [1] := by
  unfold Loop.indices Loop.valid Loop.tuple Loop.rounds
  have rel : lessAt (Exec.core (oneEdge m)) = fun x y => decide (x = 0 ∧ y = 1) := by
    rw [edge_core]
    funext x y
    rcases x with _ | _ | x <;> rcases y with _ | _ | y <;> rfl
  rw [rel, edge_core]
  simp only [List.length_cons, List.length_nil]
  decide +kernel

theorem edge_times (m : ℕ) :
    let I := oneEdge m
    (pairedLiteral I).result.last = outsideTicks I + interpolationTicks I 1 ∧
    (adaptiveLiteral I).result.last = outsideTicks I + interpolationTicks I 1 + 11 := by
  have proper := oneEdge_proper m
  have js := ((canonical_iff _ _).mp (automatic_proper _ proper.1 proper.2).1).1.1
  have calls := (automatic_spec (oneEdge m)).2.2
  rw [ite_eq_left proper] at calls
  have q := congrArg List.length js
  simp only [List.length_map, calls, edge_indices, List.length_cons, List.length_nil] at q
  have delta : offset (oneEdge m) = 11 := by simp [offset, edge_core]
  dsimp only
  simp only [adaptive_time, adaptiveTicks, ite_eq_left proper, q, delta, paired_time,
    pairedTicks, edge_indices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, and_self]

end HasseCounting.Stack.SampleSweep.Segment
