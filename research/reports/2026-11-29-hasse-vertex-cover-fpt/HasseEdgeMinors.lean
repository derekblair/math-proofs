import HasseEdgeCurves

/-! An integer check for a selection of up to two grid columns.
Every appended minor has order at most three. The same check works
for the full grid and the two-column successor system. -/
namespace HasseCounting.Stack.Minor
open Grid Odometer Differences
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private def smallDet (n : ℕ) (A : ℕ → ℕ → ℤ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => A 0 0
  | 2 => A 0 0 * A 1 1 - A 0 1 * A 1 0
  | 3 => A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)
       - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)
       + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)
  | _ => 0

private theorem smallDet_eq (n : ℕ) (hn : n ≤ 3) (A : ℕ → ℕ → ℤ) :
    smallDet n A = (Matrix.of fun i j : Fin n => A i j).det := by
  interval_cases n
  · rw [Matrix.det_isEmpty] <;> rfl
  · rw [Matrix.det_fin_one] <;> rfl
  · norm_num [Matrix.det_fin_two, smallDet] <;> ring
  · norm_num [Matrix.det_fin_three, smallDet] <;> ring

private def checkCurve (n : ℕ) (A : ℕ → ℕ → ℕ → ℤ) : Bool :=
  let f := fun t => smallDet n (A t)
  decide (f 2 ≠ 0 ∧ f 3 ≠ 0 ∧ f 4 ≠ 0 ∧ 0 < f 5 * f 5) &&
    (List.range (n+1)).all (fun j => decide (0 ≤ f 5 * difference j f 5))

private theorem small_curve {n : ℕ} (hn : n ≤ 3) (A : ℕ → ℕ → ℕ → ℤ)
    (ok : checkCurve n A = true)
    (step : ∀ i j a, A (a+1) i j - A a i j = A 1 i j - A 0 i j) : GridCurve n A := by
  simp only [checkCurve, smallDet_eq n hn, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ok
  have row : SignRow 5 n A := by
    refine ⟨ok.1.2.2.2, fun j hj => ?_⟩
    exact ok.2 j (List.mem_range.mpr (by omega))
  refine ⟨fun t ht => ?_, (row.propagate step (by decide : 5 ≤ 21)).2⟩
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t by omega) with rfl | rfl | rfl | late
  · exact ok.1.1
  · exact ok.1.2.1
  · exact ok.1.2.2.1
  have pos := row.tail step late
  intro zero
  simp [zero] at pos

private def sample (t : ℕ) := pt (acceptZ 2) powerZ t

private def checkMask (ps v : List ℕ) : Bool :=
  let qs := picks v 0 6
  if ps.length = qs.length then
    checkCurve ps.length (fun t => sub (sample t) qs ps) &&
      (skips v 0 6).all (fun k =>
        checkCurve (ps.length+1) (fun t => augSub (sample t) qs ps k))
  else true

def checkEdgeRows (ps : List ℕ) : Bool :=
  (List.range 64).all (fun j => checkMask ps (unrank 2 6 j))

private theorem sample_step (i j a : ℕ) :
    sample (a+1) i j - sample a i j = sample 1 i j - sample 0 i j := by
  simp only [sample, pt, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

/-- Read the six row bits after all c column bits, even if most of
the columns were skipped. The free row is appended last. -/
theorem edge_small_round (c : ℕ) (w : List ℕ)
    (len : w.length = c+6) (bits : ∀ d ∈ w, d < 2)
    (size : (picks w 0 c).length ≤ 2) (checked : checkEdgeRows (picks w 0 c) = true)
    (same : (picks w 0 c).length = (picks w c 6).length) :
    GridCurve (picks w 0 c).length
      (fun t => sub (pt (acceptZ 2) powerZ t) (picks w c 6) (picks w 0 c)) ∧
    ∀ k ∈ skips w c 6, GridCurve ((picks w 0 c).length+1)
      (fun t => augSub (pt (acceptZ 2) powerZ t) (picks w c 6) (picks w 0 c) k) := by
  have dim : (w.drop c).length = 6 := by rw [List.length_drop, len]; omega
  have ds : ∀ d ∈ w.drop c, d < 2 := fun d h => bits d (List.mem_of_mem_drop h)
  have idx := rank_lt ds
  rw [dim] at idx
  unfold checkEdgeRows at checked
  have ok := List.all_eq_true.mp checked _ (List.mem_range.mpr idx)
  change checkMask (picks w 0 c) (unrank 2 6 (rank 2 (w.drop c))) = true at ok
  rw [← dim, unrank_rank ds] at ok
  have rows : picks (w.drop c) 0 6 = picks w c 6 := by
    simp only [picks, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have free : skips (w.drop c) 0 6 = skips w c 6 := by
    simp only [skips, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp only [checkMask, rows, free, ite_eq_left same, Bool.and_eq_true, List.all_eq_true] at ok
  constructor
  · refine small_curve (n := (picks w 0 c).length) (by omega)
      (fun b => sub (sample b) (picks w c 6) (picks w 0 c)) ok.1 ?_
    intro i j a
    unfold sub
    exact sample_step _ _ _
  · intro k hk
    refine small_curve (n := (picks w 0 c).length+1) (by omega)
      (fun b => augSub (sample b) (picks w c 6) (picks w 0 c) k) (ok.2 k hk) ?_
    intro i j a
    by_cases hj : j = (picks w 0 c).length
    · simp [augSub, hj]
    · simp only [augSub, ite_eq_right hj]
      exact sample_step _ _ _

theorem edge_checked_round (t c : ℕ) (ht : 2 ≤ t) (w : List ℕ)
    (len : w.length = c+6) (bits : ∀ d ∈ w, d < 2)
    (size : (picks w 0 c).length ≤ 2) (checked : checkEdgeRows (picks w 0 c) = true)
    (same : (picks w 0 c).length = (picks w c 6).length) :
    (Matrix.of fun i j : Fin (picks w 0 c).length =>
      sub (pt (acceptZ 2) powerZ t) (picks w c 6) (picks w 0 c) i j).det ≠ 0 ∧
    ∀ k ∈ skips w c 6, (Matrix.of fun i j : Fin ((picks w 0 c).length+1) =>
      augSub (pt (acceptZ 2) powerZ t) (picks w c 6) (picks w 0 c) k i j).det ≠ 0 := by
  obtain ⟨raw,aug⟩ := edge_small_round c w len bits size checked same
  exact ⟨raw.1 t ht, fun k hk => (aug k hk).1 t ht⟩

end HasseCounting.Stack.Minor
