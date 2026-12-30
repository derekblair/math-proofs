import HasseGridTables
import HasseReconstructionTime

/-! One augmented minor suffices to exclude the first grid point.
The first column has value four on both rows 2 and 3 at this point.
The zero determinant is detected at every word width. -/
namespace HasseCounting.Stack
open Grid Minor

theorem edge_reject_one (W : ℕ) :
    minorsBad W (pt (acceptZ 2) powerZ 1) 10 6 ≠ 0 := by
  let w : List ℕ := [1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]
  have singular :
      (Matrix.of fun i j : Fin 2 => augSub (pt (acceptZ 2) powerZ 1) [2] [0] 3 i j).det = 0 := by
    rw [Matrix.det_fin_two]
    decide
  intro pass
  have round := minorsBad_eq_zero_iff.mp pass w rfl (by simp [w])
  rw [roundBad, show picks w 0 10 = [0] by rfl, show picks w 10 6 = [2] by rfl,
    ite_eq_left (show ([0] : List ℕ).length = [2].length from rfl), Nat.add_eq_zero_iff, List.sum_eq_zero_iff] at round
  have free : 3 ∈ skips w 10 6 := by unfold w; decide
  have hit := round.2 _ (List.mem_map.mpr ⟨3, free, rfl⟩)
  change bad W (Matrix.of fun i j : Fin 2 =>
    augSub (pt (acceptZ 2) powerZ 1) [2] [0] 3 i j).det = 0 at hit
  rw [singular] at hit
  have lo : -(2:ℤ)^W ≤ 0 := neg_nonpos.mpr (by positivity)
  exact (bad_eq_zero_iff lo (by positivity)).mp hit rfl

theorem Reader.edge_one_not_mem (n : ℕ) : 1 ∉ Reader.tableNodes 2 n := by
  intro mem
  unfold Reader.tableNodes Reader.kept at mem
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
  change j+1 = 1 at eq
  have : j = 0 := by omega
  subst j
  exact edge_reject_one (Layout.width 2 n) (of_decide_eq_true (List.mem_filter.mp hj).2)

end HasseCounting.Stack
