import HasseEmptyKernel

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Arith Routines PointEval
set_option maxHeartbeats 1100000

theorem emptyCost_le {w n t W : ℕ} (hw : w < W) (hn : n ≤ W) (ht : t ≤ W) :
    emptyCost w n t ≤ 4096 * W^3 := by
  calc
    _ ≤ emptyCost W W W := by
      unfold emptyCost Two.assembleCost Two.prepCost Two.stepCost Two.dotCost
        cellCost mulCost Mul.ticks Div.ticks
      gcongr
    _ ≤ _ := by
      unfold emptyCost Two.assembleCost Two.prepCost Two.stepCost Two.dotCost
        cellCost mulCost Mul.ticks Div.ticks
      have h1 : 1 ≤ W := by omega
      have h2 := Nat.pow_le_pow_right h1 (show 2 ≤ 3 by decide)
      have h3 : W ≤ W^3 := Nat.le_self_pow (by decide) _
      ring_nf
      omega

noncomputable def emptyTime (I : Input) := 4096 * (width I)^3

theorem emptyKernel (I : Input) (j : ℕ) (h : Points.order I j = List.nil) :
    Kernel emptySolve (context I j) (width I) (Reader.retained I).length
      (Reader.retained I) (numerator I j) (emptyTime I) := by
  let l := (Exec.core I).length
  let m := Reader.scale l * (I.n+1)
  have hn : I.n+1 ≤ m := Nat.le_mul_of_pos_left _ (by unfold Reader.scale; omega)
  have hm : m ≤ width I := by
    change m ≤ 8*m^3
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) m).trans (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (show width I ≠ 0 by omega)
  intro t ht rest out
  have hg : t ≤ m := by
    obtain ⟨i,hi,_,rfl⟩ := Reader.mem_kept.mp ht
    rw [vertex_card] at hi
    refine Nat.le_trans hi ((Nat.le_succ _).trans ((Points.points_two_pow l I.n).trans
      (Nat.mul_le_mul_right _ ?_)))
    have e : Points.pointsExp l ≤ 2^4*(2*l+1)^2 := by unfold Points.pointsExp types; nlinarith
    have g : 2^Points.pointsExp l ≤ Reader.countFactor l := Nat.pow_le_pow_right (by decide) e
    unfold Reader.scale
    omega
  rw [hw]
  exact (emptySolve_runs I j t h ht w hw _ rest out).mono
    (emptyCost_le (W := width I) (by omega) (by omega) (hg.trans hm))

def emptyFactor (k : ℕ) := 4096 * (8 * (Reader.scale (2*k))^3)^3

theorem emptyFactor_prim : Nat.Primrec emptyFactor :=
  HasseCounting.times (Nat.Primrec.const 4096)
    (power Reader.width_primitive (Nat.Primrec.const 3))

theorem emptyTime_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    emptyTime I ≤ emptyFactor k * ((encodeInput I).length+1)^9 := by
  refine (Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left (Reader.width_bound I hk) 3)).trans ?_
  unfold emptyFactor
  rw [mul_pow, ← pow_mul, ← mul_assoc]

end HasseCounting.Stack.SampleSweep
