import HasseEmptyKernel

namespace HasseCounting.Stack.SampleSweep
open HasseVertexCoverFPT Arith Routines PointEval
set_option maxHeartbeats 1100000

/-- Only the n iterations of the two-slot recurrence repeat the
quadratic word operations. The unary point is read just once. -/
theorem emptyCost_le {w n t W : ℕ} (hw : w < W) (ht : t ≤ W) :
    emptyCost w n t ≤ 4096 * W^2 * (n+1) := by
  cases W with
  | zero => omega
  | succ u =>
    change emptyCost w n t ≤ 4096 * (u+1)^2 * (n+1)
    calc
      _ ≤ emptyCost u n (u+1) := by
        unfold emptyCost Two.assembleCost Two.prepCost Two.stepCost Two.dotCost
          cellCost mulCost Mul.ticks Div.ticks
        gcongr <;> omega
      _ ≤ _ := by
        unfold emptyCost Two.assembleCost Two.prepCost Two.stepCost Two.dotCost
          cellCost mulCost Mul.ticks Div.ticks
        ring_nf
        omega

noncomputable def emptyTime (I : Input) := 4096 * (width I)^2 * (I.n+1)

/-- Census packing, slot initialization, routing and root cleanup each
fit a single quadratic allowance, including on the empty input. -/
theorem emptyTime_square (I : Input) : 4096 * (width I)^2 ≤ emptyTime I :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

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
    (emptyCost_le (W := width I) (by omega) (hg.trans hm))

def emptyFactor (k : ℕ) := 4096 * (8 * (Reader.scale (2*k))^3)^2

theorem emptyFactor_prim : Nat.Primrec emptyFactor :=
  HasseCounting.times (Nat.Primrec.const 4096)
    (power Reader.width_primitive (Nat.Primrec.const 2))

theorem emptyTime_bound (I : Input) {k : ℕ} (hk : hasCoverAtMost I k) :
    emptyTime I ≤ emptyFactor k * (I.n+1)^7 := by
  calc
    _ ≤ 4096 * (8 * Reader.scale (2*k)^3 * (I.n+1)^3)^2 * (I.n+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096
        (Nat.pow_le_pow_left (Reader.width_labels I hk) 2))
    _ = _ := by unfold emptyFactor; ring

end HasseCounting.Stack.SampleSweep
