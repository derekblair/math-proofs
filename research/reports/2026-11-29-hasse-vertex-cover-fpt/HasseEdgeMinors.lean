import HasseMinorSigns

/-! The ordinary one-edge system has only two inactive columns. Its
minor test has 256 masks, with determinants of order at most three.
Compute the three early values and the signed difference row at five
in integers, without evaluating the order-168 system determinant. -/
namespace HasseCounting.Stack.Minor
open Grid Odometer Differences
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

private def smallDet (n : ℕ) (A : ℕ → ℕ → ℤ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => A 0 0
  | 2 => A 0 0 * A 1 1 - A 0 1 * A 1 0
  | _ => A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)
       - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)
       + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

private theorem smallDet_eq (n : ℕ) (hn : n ≤ 3) (A : ℕ → ℕ → ℤ) :
    smallDet n A = (Matrix.of fun i j : Fin n => A i j).det := by
  interval_cases n
  · rw [Matrix.det_isEmpty] <;> rfl
  · rw [Matrix.det_fin_one] <;> rfl
  · rw [Matrix.det_fin_two]
    norm_num [smallDet] <;> ring
  · rw [Matrix.det_fin_three]
    norm_num [smallDet] <;> ring

private def checkCurve (n : ℕ) (A : ℕ → ℕ → ℕ → ℤ) : Bool :=
  let f := fun t => smallDet n (A t)
  decide (f 2 ≠ 0 ∧ f 3 ≠ 0 ∧ f 4 ≠ 0 ∧ 0 < f 5 * f 5) &&
    (List.range (n+1)).all (fun j => decide (0 ≤ f 5 * difference j f 5))

private theorem curve_ne {n : ℕ} (hn : n ≤ 3) (A : ℕ → ℕ → ℕ → ℤ)
    (ok : checkCurve n A = true)
    (step : ∀ i j a, A (a+1) i j - A a i j = A 1 i j - A 0 i j)
    (t : ℕ) (ht : 2 ≤ t) : detCurve n A t ≠ 0 := by
  simp only [checkCurve, smallDet_eq n hn, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ok
  have row : SignRow 5 n A := by
    refine ⟨ok.1.2.2.2, fun j hj => ?_⟩
    exact ok.2 j (List.mem_range.mpr (by omega))
  rcases (show t = 2 ∨ t = 3 ∨ t = 4 ∨ 5 ≤ t by omega) with rfl | rfl | rfl | late
  · exact ok.1.1
  · exact ok.1.2.1
  · exact ok.1.2.2.1
  have pos := row.tail step late
  intro zero
  simp [zero] at pos

private def twoCols (t : ℕ) := pt (acceptZ 2) powerZ t

private def checkMask (w : List ℕ) : Bool :=
  let ps := picks w 0 2
  let qs := picks w 2 6
  if ps.length = qs.length then
    checkCurve ps.length (fun t => sub (twoCols t) qs ps) &&
      (skips w 2 6).all (fun k =>
        checkCurve (ps.length+1) (fun t => augSub (twoCols t) qs ps k))
  else true

set_option maxHeartbeats 8000000 in
private theorem all_masks :
    (List.range 256).all (fun j => checkMask (unrank 2 8 j)) = true := by
  decide +kernel

private theorem twoCols_step (i j a : ℕ) :
    twoCols (a+1) i j - twoCols a i j = twoCols 1 i j - twoCols 0 i j := by
  simp only [twoCols, pt, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  ring

/-- Every ordinary and appended minor in the restricted sweep is
nonsingular at every integer sample from two onward. -/
theorem edge_two_cols (t W E : ℕ) (ht : 2 ≤ t)
    (bound : ∀ q < 6, ∀ p < 2, |pt (acceptZ 2) powerZ t q p| ≤ E)
    (pos : 1 ≤ E) (room : (2+1).factorial * E^(2+1) < 2^W) :
    minorsBad W (pt (acceptZ 2) powerZ t) 2 6 = 0 := by
  rw [minorsBad_eq_zero_iff]
  intro w len bits
  have idx : rank 2 w < 256 := by
    have h := rank_lt bits
    rw [len] at h
    exact h
  have ok := List.all_eq_true.mp all_masks _ (List.mem_range.mpr idx)
  change checkMask (unrank 2 8 (rank 2 w)) = true at ok
  rw [show 8 = w.length from len.symm, unrank_rank bits] at ok
  rw [roundBad_eq_zero_iff bound pos room]
  intro same
  simp only [checkMask, ite_eq_left same, Bool.and_eq_true, List.all_eq_true] at ok
  have size := length_picks_le w 0 2
  constructor
  · refine curve_ne (n := (picks w 0 2).length) (by omega)
      (fun b => sub (twoCols b) (picks w 2 6) (picks w 0 2)) ok.1 ?_ t ht
    intro i j a
    unfold sub
    exact twoCols_step _ _ _
  · intro k hk
    refine curve_ne (n := (picks w 0 2).length+1) (by omega)
      (fun b => augSub (twoCols b) (picks w 2 6) (picks w 0 2) k) (ok.2 k hk) ?_ t ht
    intro i j a
    by_cases hj : j = (picks w 0 2).length
    · simp [augSub, hj]
    · simp only [augSub, ite_eq_right hj]
      exact twoCols_step _ _ _

end HasseCounting.Stack.Minor
