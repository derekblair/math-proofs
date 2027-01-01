import MathProofs.HasseJump.SixCycleOrder

/-! # Transfer of a subfactorial parameter dependence

A discrete test for log(f(w)+1) = o((w+1) log(w+2)) avoids rounding
exponents. The reduction uses a maximum over all possible target widths.
The lower bound for directed feedback vertex set is an explicit premise.
-/

namespace HasseJump.SixCycle
open Finset HasseTreedepth Param

/-- Every fixed power of f+1 is bounded by a constant times (w+2)^(w+1). -/
def SmallFactor (f : ℕ → ℕ) : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ w : ℕ, (f w + 1)^d ≤ C * (w+2)^(w+1)

/-- The size exponent is independent of the parameter. -/
def Fast (M : CostModel) {α β : Type} [Code α] [Code β] (value : α → β)
    (size param : α → ℕ) : Prop :=
  ∃ (t : α → ℕ) (f : ℕ → ℕ) (e : ℕ), M.Runs value t ∧ SmallFactor f ∧
    ∀ x, t x ≤ f (param x) * (size x + 1)^e

def peak (f : ℕ → ℕ) (w : ℕ) :=
  (range (2*w+1 + 1)).sup f

theorem le_peak (f : ℕ → ℕ) {k w : ℕ} (h : k ≤ 2*w+1) :
    f k ≤ peak f w :=
  Finset.le_sup (f := f) (mem_range.mpr (Nat.lt_succ_of_le h))

private theorem scale {k w : ℕ} (h : k ≤ 2*w+1) :
    (k+2)^(k+1) ≤ ((w+2)^(w+1))^4 := by
  have base : k+2 ≤ (w+2)^2 := by nlinarith
  calc
    _ ≤ ((w+2)^2)^(k+1) := Nat.pow_le_pow_left base _
    _ = (w+2)^(2*(k+1)) := (pow_mul _ _ _).symm
    _ ≤ (w+2)^((w+1)*4) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := pow_mul _ _ _

/-- A nonmonotone factor is allowed. The maximum is achieved, so the
constant in the growth test does not depend on the number of candidates. -/
theorem SmallFactor.peak {f : ℕ → ℕ} (hf : SmallFactor f) : SmallFactor (peak f) := by
  intro d
  obtain ⟨C,bound⟩ := hf (d * 4)
  refine ⟨C+1,fun w => ?_⟩
  have ne : (range (2*w+1 + 1)).Nonempty :=
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨k,hk,eq⟩ := Finset.exists_mem_eq_sup _ ne f
  have h : k ≤ 2*w+1 := Nat.le_of_lt_succ (mem_range.mp hk)
  unfold HasseJump.SixCycle.peak
  rw [eq]
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [← pow_mul,mul_pow]
  have c : C ≤ (C+1)^4 :=
    (show C ≤ (C+1)^1 by simp).trans (succ_pow_le (by decide))
  exact (bound k).trans (Nat.mul_le_mul c (scale h))

theorem SmallFactor.affine {f : ℕ → ℕ} (hf : SmallFactor f) (a b : ℕ) :
    SmallFactor (fun w => a + b * f w) := by
  intro d
  obtain ⟨C,bound⟩ := hf d
  refine ⟨(a+b+1)^d * C,fun w => ?_⟩
  have h : a + b * f w + 1 ≤ (a+b+1) * (f w + 1) := by nlinarith
  refine (Nat.pow_le_pow_left h d).trans ?_
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ (bound w)

def FastJump (M : CostModel) :=
  Fast M jumpValue (fun p => p.val.code.N) (fun p => treewidth (HasseAdj p.val.code.rel))

def FastFeedback (M : CostModel) :=
  Fast M feedback Instance.n Instance.sourceWidth

def FastOrder (M : CostModel) :=
  ∃ solve : ShortOrder → List ℕ, ReturnsOptimal solve ∧
    Fast M solve (fun p => p.val.code.N) (fun p => treewidth (HasseAdj p.val.code.rel))

private theorem transfer {M : CostModel} {Y : Type} [Code Y] {solve : ShortOrder → Y}
    (fast : Fast M solve (fun p => p.val.code.N) (fun p => treewidth (HasseAdj p.val.code.rel)))
    (reduce : ∀ {t}, M.Runs solve t →
      ∃ p, PolyIn p Instance.n ∧ M.Runs feedback (fun x => p x + t x.reduce)) :
    FastFeedback M := by
  obtain ⟨t,f,e,run,hf,bound⟩ := fast
  obtain ⟨p,⟨A,b,poly⟩,machine⟩ := reduce run
  refine ⟨_,_,b + 2*e,machine,hf.peak.affine A (5^e),fun x => ?_⟩
  have sz : x.reduce.val.code.N + 1 ≤ 5 * (x.n + 1)^2 :=
    (Nat.add_le_add (output_size x) (one_le_succ_pow x.n 2)).trans_eq
      (Nat.succ_mul 4 ((x.n + 1)^2)).symm
  have q : t x.reduce ≤ (5^e * peak f x.sourceWidth) * (x.n+1)^(2*e) := by
    refine (bound x.reduce).trans ((Nat.mul_le_mul (le_peak f x.target_width)
      (Nat.pow_le_pow_left sz e)).trans ?_)
    rw [mul_pow,← pow_mul]
    exact le_of_eq (by ring)
  rw [add_mul]
  exact Nat.add_le_add
    ((poly x).trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_right b (2*e)))))
    (q.trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_left (2*e) b))))

/-- Either output format suffices for one call on a height-two order. -/
theorem feedback_of_jump {M : CostModel} (fast : FastJump M) : FastFeedback M :=
  transfer fast runs_feedback

theorem feedback_of_order {M : CostModel} (fast : FastOrder M) : FastFeedback M := by
  obtain ⟨solve,ok,bound⟩ := fast
  exact transfer bound (runs_feedback_of_order ok)

/-- The formal lower bound is relative to the DFVS lower bound in the same
model. No hardness assumption is built into the cost model. -/
theorem jump_lower {M : CostModel} (lower : ¬ FastFeedback M) : ¬ FastJump M :=
  fun fast => lower (feedback_of_jump fast)

theorem order_lower {M : CostModel} (lower : ¬ FastFeedback M) : ¬ FastOrder M :=
  fun fast => lower (feedback_of_order fast)

end HasseJump.SixCycle
