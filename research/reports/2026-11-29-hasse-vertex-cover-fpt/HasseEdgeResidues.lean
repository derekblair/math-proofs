import HasseEdgeDrainBounds
import HasseGridPairs

/-! Evaluate each oriented determinant once at B. The tables at B and t
agree modulo B-t, so a centered remainder recovers the signed integer
determinant at t. This preserves zero tests and the order of the appended
row, and works throughout all four grids. -/
namespace HasseCounting.Stack.Minor.Residue
open Grid Odometer
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 400

def base : ℕ := 2^328

def recover (t : ℕ) (x : ℤ) : ℤ :=
  (x + 2^320) % ((base : ℤ) - t) - 2^320

private theorem det_congr {A B : ℕ → ℕ → ℤ} {m : ℤ}
    (same : ∀ i j, Int.ModEq m (A i j) (B i j)) (d : ℕ) :
    Int.ModEq m (Matrix.of fun i j : Fin d => A i j).det
      (Matrix.of fun i j : Fin d => B i j).det := by
  have diag (w : List ℕ) (k : ℕ) : Int.ModEq m (Det.diag A k w) (Det.diag B k w) := by
    induction w generalizing k with
    | nil => rfl
    | cons i w ih =>
      rw [Det.diag, Det.diag]
      exact (same i k).mul (ih (k+1))
  have total (j : ℕ) : Int.ModEq m (Det.psum d A j) (Det.psum d B j) := by
    induction j with
    | zero => simp [Det.psum, Int.ModEq]
    | succ j ih =>
      rw [Det.psum, Det.psum, Finset.sum_range_succ, Finset.sum_range_succ]
      refine ih.add ?_
      split
      · unfold Det.term
        exact Int.ModEq.mul (by rfl) (diag _ 0)
      · rfl
  rw [← Det.psum_det, ← Det.psum_det]
  exact total _

private def table (t : ℕ) := pt (acceptZ 2) powerZ t

private theorem read_det {A B : ℕ → ℕ → ℤ} {t : ℕ}
    (same : ∀ i j, Int.ModEq ((base : ℤ)-t) (A i j) (B i j)) (d : ℕ) :
    recover t (Matrix.of fun i j : Fin d => A i j).det =
      recover t (Matrix.of fun i j : Fin d => B i j).det := by
  unfold recover
  exact congrArg (fun z : ℤ => z - 2^320)
    ((det_congr same d).add (show Int.ModEq ((base : ℤ)-t) (2^320) (2^320) by rfl))

private theorem read_table (t : ℕ) (w : List ℕ) :
    (roundValues (table base) 10 6 w).map (recover t) =
      (roundValues (table t) 10 6 w).map (recover t) := by
  have arg : Int.ModEq ((base : ℤ)-t) (base : ℤ) (t : ℤ) := by
    change (base : ℤ) % ((base : ℤ)-t) = (t : ℤ) % ((base : ℤ)-t)
    symm
    rw [Int.emod_eq_add_self_emod, show (t : ℤ) + ((base : ℤ)-t) = base by omega]
  have entry (i j : ℕ) :
      Int.ModEq ((base : ℤ)-t) (table base i j) (table t i j) :=
    Int.ModEq.add (show Int.ModEq ((base : ℤ)-t) (acceptZ 2 i j) (acceptZ 2 i j) by rfl)
      (arg.mul (show Int.ModEq ((base : ℤ)-t) (powerZ i j) (powerZ i j) by rfl))
  by_cases hl : (picks w 0 10).length = (picks w 10 6).length
  · simp only [roundValues, ite_eq_left hl, List.map_append, List.map_map]
    refine congrArg₂ List.append ?_ ?_
    · by_cases nil : picks w 0 10 = []
      · simp [nil]
      simp only [ite_eq_right nil, List.map_singleton]
      exact congrArg (fun z : ℤ => [z]) (read_det
        (A := sub (table base) (picks w 10 6) (picks w 0 10))
        (B := sub (table t) (picks w 10 6) (picks w 0 10))
        (t := t) (fun _ _ => entry _ _) _)
    · refine List.map_congr_left fun k _ => ?_
      refine read_det (t := t)
        (A := augSub (table base) (picks w 10 6) (picks w 0 10) k)
        (B := augSub (table t) (picks w 10 6) (picks w 0 10) k) ?_ _
      intro i j
      unfold augSub
      split
      · rfl
      exact entry _ _
  · simp [roundValues, hl]

private theorem read_exact {t : ℕ} (ht : t ≤ 60555271) (w : List ℕ) :
    (roundValues (table t) 10 6 w).map (recover t) = roundValues (table t) 10 6 w := by
  refine Eq.trans ?_ (List.map_id _)
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨lo, hi⟩ := edge_word_range ht w x hx
  have room : (2:ℤ)^320 + 2^320 + 60555271 < (base : ℤ) := by decide
  unfold recover
  have low : 0 ≤ x + (2:ℤ)^320 := by omega
  have high : x + (2:ℤ)^320 < (base : ℤ) - t := by omega
  rw [Int.emod_eq_of_lt low high]
  change x + (2:ℤ)^320 - 2^320 = x
  omega

private def evaluate (d : ℕ) (A : ℕ → ℕ → ℤ) :=
  if d ≤ 3 then smallDet d A else
    if d ≤ 6 then largeDet d A else Det.psum d A (d^d)

private theorem evaluate_eq (d : ℕ) (A : ℕ → ℕ → ℤ) :
    evaluate d A = (Matrix.of fun i j : Fin d => A i j).det := by
  unfold evaluate
  split
  · exact smallDet_eq d (by omega) A
  split
  · exact largeDet_eq (by omega) (by omega) A
  exact Det.psum_det d A

/-- Each value retains its machine orientation. On an empty mask only
the six singleton augmentations contribute. -/
def codes (w : List ℕ) : List ℤ :=
  let ps := picks w 0 10
  let qs := picks w 10 6
  if ps.length = qs.length then
    (if ps = [] then [] else [evaluate ps.length (sub (table base) qs ps)]) ++
      (skips w 10 6).map fun k => evaluate (ps.length+1) (augSub (table base) qs ps k)
  else []

theorem recover_codes {t : ℕ} (ht : t ≤ 60555271) (w : List ℕ) :
    (codes w).map (recover t) = roundValues (pt (acceptZ 2) powerZ t) 10 6 w := by
  have eq : codes w = roundValues (table base) 10 6 w := by
    simp only [codes, evaluate_eq, roundValues]
  rw [eq, read_table, read_exact ht]; rfl

end HasseCounting.Stack.Minor.Residue
