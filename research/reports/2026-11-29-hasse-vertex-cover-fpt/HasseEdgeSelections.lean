import HasseEdgeMinors

/-! For each possible first column check its singleton and the pairs
with strictly larger second column. The odometer always supplies
columns in increasing order, irrespective of the order of masks. -/
namespace HasseCounting.Stack.Minor
open Grid
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private def startingAt (i : ℕ) :=
  checkEdgeRows [i] && (List.range 10).all (fun j =>
    if i < j then checkEdgeRows [i,j] else true)

-- Separate kernel reductions, each with at most ten selections.
set_option maxHeartbeats 12000000 in
private theorem checked_start (i : Fin 10) : startingAt i.val = true := by
  fin_cases i <;> decide +kernel

private theorem selections (ps : List ℕ) (size : ps.length ≤ 2)
    (bound : ∀ i ∈ ps, i < 10) (sorted : ps.Pairwise (· < ·)) :
    checkEdgeRows ps = true := by
  cases ps with
  | nil => decide +kernel
  | cons i rest =>
    have hi := bound i (by simp)
    have ok : startingAt i = true := checked_start ⟨i,hi⟩
    rw [startingAt, Bool.and_eq_true, List.all_eq_true] at ok
    cases rest with
    | nil => exact ok.1
    | cons j tail =>
      have empty : tail = [] := by
        simp only [List.length_cons] at size
        exact List.length_eq_zero_iff.mp (by omega)
      subst tail
      have hj := bound j (by simp)
      have lt : i < j := (List.pairwise_cons.mp sorted).1 j (by simp)
      have pair := ok.2 j (List.mem_range.mpr hj)
      rwa [ite_eq_left lt] at pair

theorem edge_selections {c : ℕ} (hc : c ≤ 10) (w : List ℕ)
    (size : (picks w 0 c).length ≤ 2) : checkEdgeRows (picks w 0 c) = true := by
  refine selections _ size (fun _ hi => lt_of_lt_of_le (lt_of_mem_picks hi) hc) ?_
  exact List.pairwise_lt_range.filter _

/-- The two-column system needs no further masks. -/
theorem edge_two_cols (t W E : ℕ) (ht : 2 ≤ t)
    (bound : ∀ q < 6, ∀ p < 2, |pt (acceptZ 2) powerZ t q p| ≤ E)
    (pos : 1 ≤ E) (room : (2+1).factorial * E^(2+1) < 2^W) :
    minorsBad W (pt (acceptZ 2) powerZ t) 2 6 = 0 := by
  rw [minorsBad_eq_zero_iff]
  intro w len bits
  rw [roundBad_eq_zero_iff bound pos room]
  have size := length_picks_le w 0 2
  exact edge_checked_round t 2 ht w len bits size (edge_selections (by decide) w size)

end HasseCounting.Stack.Minor
