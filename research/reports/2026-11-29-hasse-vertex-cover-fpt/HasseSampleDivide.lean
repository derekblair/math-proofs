import HasseCramerOrder
import HasseSampleDet
import HasseBankFrame
import HasseLevelCell

/-! Use the sample width even for the scaled Cramer words. Once the
divisor is bounded, exactness bounds the replaced determinant as well. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith Routines CoMoMRecursiveEvaluator CoMoMActualStep CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r R B n w u : ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
  {m : Fin M → ℕ} {p : Alphabet (r+1) →₀ ℤ}

noncomputable def orderedInputs (row : Unknown (Alphabet r) (Fin M) ≃ Row (Alphabet r) (Fin M))
    (v : Store Reg) (W l : ℕ)
    (i : Unknown (Alphabet r) (Fin M)) (m : Fin M → ℕ)
    (d : Fin M → Alphabet r → ℤ) (z : Fin M → ℤ) (N : Alphabet r → ℤ)
    (x : Unknown (Alphabet r) (Fin M) → ℤ) :=
  let A : Matrix _ _ ℤ := Matrix.of fun t j => FrameSolve.entry d m j (row t)
  let rhs := FrameSolve.scaled m z N l x ∘ row
  v[a ↦ enc W (A.updateCol i rhs).det][b ↦ enc W ((l+1 : ℤ) * A.det)]

noncomputable def cramerInputs (v : Store Reg) (W l : ℕ)
    (i : Unknown (Alphabet r) (Fin M)) (m : Fin M → ℕ)
    (d : Fin M → Alphabet r → ℤ) (z : Fin M → ℤ) (N : Alphabet r → ℤ)
    (x : Unknown (Alphabet r) (Fin M) → ℤ) :=
  orderedInputs (squareIndexEquiv (Alphabet r) (Fin M)) v W l i m d z N x

theorem orderedDivide_exact (row : Unknown (Alphabet r) (Fin M) ≃ Row (Alphabet r) (Fin M))
    (room : SampleWidth R B n w u)
    (h : Ready R B n (r+1) D m p) (hk : Fintype.card (Fin M) ≤ B)
    (l : ℕ) (hl : l+1 ≤ n) (i : Unknown (Alphabet r) (Fin M))
    (d : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (hd : ∀ k j, D k (.inl j) = d k j)
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (v : Store Reg) (hv : CellScratch v) :
    let N := subTarget (⇑p)
    let x := fun j : Unknown (Alphabet r) (Fin M) => levelCell D m N l j.2.val j.1
    Runs finishCell (orderedInputs row v (w+1) l i m d zeta N x)
      (v[total ↦ enc (w+1) (levelCell D m N (l+1) i.2.val i.1)])
      (quotientTicks w (orderedInputs row v (w+1) l i m d zeta N x)) := by
  intro N x
  let A : Matrix _ _ ℤ := Matrix.of fun t j => FrameSolve.entry d m j (row t)
  let rhs := FrameSolve.scaled m zeta N l x ∘ row
  let num := (A.updateCol i rhs).det
  let den := (l+1 : ℤ) * A.det
  obtain ⟨nz0,y,hy,eq,ey0⟩ := FrameSolve.exact_step h hk l hl i d zeta x hd hz
    (levelCell_cast h l (by omega))
  obtain ⟨nz,ey,same⟩ := FrameSolve.orderedExact (FrameSolve.entry d m)
    (FrameSolve.scaled m zeta N l x) i row (squareIndexEquiv (Alphabet r) (Fin M))
    (l+1) y nz0 ey0
  change num = (y : ℤ) * den at ey
  have det : |A.det| ≤ (2:ℤ)^detBits u := same.le.trans (room.det h hk d hd)
  have bound : (2 : ℤ)^bitBudget R B n * |den| < 2^w := by
    have lt : (l+1 : ℤ) < 2^n := by exact_mod_cast hl.trans_lt Nat.lt_two_pow_self
    have pos : 0 < |A.det| := abs_pos.mpr (right_ne_zero_of_mul nz)
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) room.room)
    unfold den
    rw [pow_add,pow_add,mul_assoc,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ l+1)]
    exact mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_right lt pos).trans_le
      (mul_le_mul_of_nonneg_left det (by positivity))) (by positivity)
  have hn : |num| < 2^w := by
    rw [ey,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hy.le) (abs_nonneg _)) bound
  have hden : |den| < 2^w := by
    have one : (1 : ℤ) ≤ 2^bitBudget R B n := one_le_pow₀ (by decide)
    exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) one) bound
  have value : levelCell D m N (l+1) i.2.val i.1 = (y:ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_natCast]
    exact (levelCell_cast h (l+1) hl i).symm.trans eq
  rw [value]
  have div := divFlow_runs alu (by decide) w num den y ey nz (abs_lt.mp hn).1.le
    (abs_lt.mp hn).2 (abs_lt.mp hden).1.le (abs_lt.mp hden).2
    (s := orderedInputs row v (w+1) l i m d zeta N x) rfl rfl
    hv.out hv.factor hv.saved hv.result hv.quo
  let u := orderedInputs row v (w+1) l i m d zeta N x
  have signA : (u a).getLastD false = decide (num < 0) :=
    sign_enc (abs_lt.mp hn).1.le (abs_lt.mp hn).2
  have signB : (u b).getLastD false = decide (den < 0) :=
    sign_enc (abs_lt.mp hden).1.le (abs_lt.mp hden).2
  rw [quotientTicks,signA,signB]
  exact transferQuotient_exact v hv w y num den div

theorem orderedDivide_runs (row : Unknown (Alphabet r) (Fin M) ≃ Row (Alphabet r) (Fin M))
    (room : SampleWidth R B n w u)
    (h : Ready R B n (r+1) D m p) (hk : Fintype.card (Fin M) ≤ B)
    (l : ℕ) (hl : l+1 ≤ n) (i : Unknown (Alphabet r) (Fin M))
    (d : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (hd : ∀ k j, D k (.inl j) = d k j)
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (v : Store Reg) (hv : CellScratch v) :
    let N := subTarget (⇑p)
    let x := fun j : Unknown (Alphabet r) (Fin M) => levelCell D m N l j.2.val j.1
    RunsLE finishCell (orderedInputs row v (w+1) l i m d zeta N x)
      (v[total ↦ enc (w+1) (levelCell D m N (l+1) i.2.val i.1)]) (finishCellCost w) :=
  (orderedDivide_exact row room h hk l hl i d zeta hd hz v hv).le (finishCellTicks_le w _ _)

theorem sampleDivide_runs (room : SampleWidth R B n w u)
    (h : Ready R B n (r+1) D m p) (hk : Fintype.card (Fin M) ≤ B)
    (l : ℕ) (hl : l+1 ≤ n) (i : Unknown (Alphabet r) (Fin M))
    (d : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (hd : ∀ k j, D k (.inl j) = d k j)
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    (v : Store Reg) (hv : CellScratch v) :
    let N := subTarget (⇑p)
    let x := fun j : Unknown (Alphabet r) (Fin M) => levelCell D m N l j.2.val j.1
    RunsLE finishCell (cramerInputs v (w+1) l i m d zeta N x)
      (v[total ↦ enc (w+1) (levelCell D m N (l+1) i.2.val i.1)]) (finishCellCost w) :=
  orderedDivide_runs (squareIndexEquiv (Alphabet r) (Fin M)) room h hk l hl i d zeta hd hz v hv

end HasseCounting.Stack.SampleSweep
