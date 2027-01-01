import HasseSuccessorDivide

namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r R B n w : ℕ} {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ}
  {p : Alphabet (r+1) →₀ ℤ}

/-- At the last level a single dot product at offset zero suffices.
The exact quotient bounds the whole numerator without a determinant budget. -/
theorem activeDivide_exact (h : Ready R B n (r+1) D m p)
    (l : ℕ) (hp : p (active (Alphabet r)) = ↑(l+1 : ℕ))
    (zeta : Fin M → ℤ) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (hw : bitBudget R B n + n ≤ w) (v : Store Reg) (hv : CellScratch v) :
    let N := fun j : Alphabet r => p (.inl j)
    let x := fun u : Unknown (Alphabet r) (Fin M) => levelCell D m N l u.2.val u.1
    let num := FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩
    Runs finishCell (v[a ↦ enc (w+1) num][b ↦ enc (w+1) (l+1 : ℤ)])
      (v[total ↦ enc (w+1) (Exec.point (r+1) D m p).num]) (finishCellTicks w false false) := by
  intro N x num
  have hl := h.limit (active (Alphabet r))
  rw [hp,Int.toNat_natCast] at hl
  obtain ⟨y,hy,ey⟩ := FrameSolve.point_nat h
  have eq : num = (y : ℤ) * (l+1 : ℤ) := by
    have pos : 0 ≤ p (active (Alphabet r)) := by omega
    have base : Exec.base D m l (cells D m p l) ⟨0,by simp [deg]⟩ = y := by
      rw [Exec.point,ite_eq_left pos,hp,Int.toNat_natCast] at ey
      rw [← FrameSolve.run_cells h]
      exact ey
    have hx : ∀ u, cells D m p l u = (x u : ℚ) := levelCell_cast h l (by omega)
    apply Int.cast_injective (α := ℚ)
    have mul := (div_eq_iff (by positivity : (l+1 : ℚ) ≠ 0)).mp base
    simpa only [num,FrameSolve.dot,hz,hx,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
      Int.cast_add,Int.cast_one] using mul
  have lt : (l+1 : ℤ) < 2^n := by exact_mod_cast hl.trans_lt Nat.lt_two_pow_self
  have small : (l+1 : ℤ) < 2^w :=
    lt.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega))
  have bound : num < 2^w := by
    rw [eq]
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hw)
    rw [pow_add]
    exact (mul_lt_mul_of_pos_right (by exact_mod_cast hy : (y:ℤ) < 2^bitBudget R B n)
      (by positivity : (0:ℤ) < l+1)).trans_le (mul_le_mul_of_nonneg_left lt.le (by positivity))
  rw [ey,Rat.num_natCast]
  have low : 0 ≤ num := by rw [eq]; positivity
  have neg : -(2:ℤ)^w ≤ 0 := neg_nonpos.mpr (by positivity)
  have div := divFlow_runs alu (by decide) w num (l+1) y eq (by positivity)
    (neg.trans low) bound (neg.trans (by positivity)) small
    (s := v[a ↦ enc (w+1) num][b ↦ enc (w+1) (l+1 : ℤ)]) rfl rfl
    hv.out hv.factor hv.saved hv.result hv.quo
  rw [decide_eq_false (not_lt.mpr low),
    decide_eq_false (show ¬ (l+1 : ℤ) < 0 by omega)] at div
  exact transferQuotient_exact v hv w y num (l+1) div

theorem activeDivide_runs (h : Ready R B n (r+1) D m p)
    (l : ℕ) (hp : p (active (Alphabet r)) = ↑(l+1 : ℕ))
    (zeta : Fin M → ℤ) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (hw : bitBudget R B n + n ≤ w) (v : Store Reg) (hv : CellScratch v) :
    let N := fun j : Alphabet r => p (.inl j)
    let x := fun u : Unknown (Alphabet r) (Fin M) => levelCell D m N l u.2.val u.1
    let num := FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩
    RunsLE finishCell (v[a ↦ enc (w+1) num][b ↦ enc (w+1) (l+1 : ℤ)])
      (v[total ↦ enc (w+1) (Exec.point (r+1) D m p).num]) (finishCellCost w) :=
  (activeDivide_exact h l hp zeta hz hw v hv).le (finishCellTicks_le w false false)

end HasseCounting.Stack.SampleSweep
