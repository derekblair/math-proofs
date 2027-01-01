import MathProofs.HasseJump.ThinBatchTime
import MathProofs.HasseJump.ThinSublinear
import MathProofs.HasseJump.ThinWidthTime

/-! # From the exponential time hypothesis for 3-SAT to the width lower bounds

The hypothesis concerns ordinary signed clauses and the declared
variable count in the same cost model as the target. There is no
hardness assumption on a graph problem or on a restricted SAT family.
-/

namespace HasseJump.Thin.SAT
open HasseTreedepth Param SixCycle

def Subexponential (M : CostModel) : Prop :=
  ∃ (t : Formula → ℕ) (e : ℕ → ℕ) (C d : ℕ), M.Runs answer t ∧ Sublinear e ∧
    ∀ x, t x ≤ 2^e x.1 * (C * (csize x + 1)^d)

def ETH (M : CostModel) := ¬ Subexponential M

theorem budget_bound (x : Formula) :
    budget x + 1 ≤ 2^profileBits x.1 * (2 * (csize x + 1)) := by
  have pos : 1 ≤ 2^profileBits x.1 := Nat.one_le_pow _ _ (by decide)
  have h := Nat.mul_le_mul_right (csize x + 1) pos
  have left : calls x.1 ≤ 2^profileBits x.1 * (csize x + 1) :=
    (calls_bound x.1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  rw [budget]
  nlinarith only [h,left]

variable {M : CostModel}

theorem sat_of_thin (fast : BinaryTime M Grid.answer Grid.size Grid.q) :
    Subexponential M := by
  obtain ⟨t,e,d,run,he,bound⟩ := fast
  obtain ⟨p,⟨C,r,hp⟩,machine⟩ := run_batch (f := fun q => 2^e q) (d := d)
    run (fun _ => Nat.one_le_pow _ _ (by decide)) bound
  refine ⟨_,_,C * 2^r,r,machine,(solver_sublinear he).add_mul profile_sublinear r,fun x => ?_⟩
  calc
    2^e (width x.1) * p x ≤ 2^e (width x.1) * (C * (budget x+1)^r) :=
      Nat.mul_le_mul_left _ (hp x)
    _ ≤ 2^e (width x.1) * (C * (2^profileBits x.1 * (2*(csize x+1)))^r) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (budget_bound x) r))
    _ = 2^(e (width x.1) + profileBits x.1*r) * (C*2^r * (csize x+1)^r) := by
      rw [pow_add,pow_mul 2 (profileBits x.1) r,mul_pow,mul_pow]
      ring

theorem thin_lower (eth : ETH M) : ¬ BinaryTime M Grid.answer Grid.size Grid.q :=
  fun fast => eth (sat_of_thin fast)

theorem width_lower (eth : ETH M) :
    (¬ BinaryTime M feedback Instance.n Instance.sourceWidth) ∧
    (¬ BinaryTime M feedback Instance.n graphPath) ∧
    WidthExcluded M id vertexCount treeParam ∧
    WidthExcluded M id vertexCount pathParam ∧
    WidthExcluded M pathOrder csize supplied ∧
    (∀ d, Excluded M (Thin.volume (d := d)) Thin.width ∧
      Excluded M (csize (α := Query d)) Thin.width) ∧
    Directed.Excluded M Directed.volume ∧ Directed.Excluded M csize :=
  common_lower (thin_lower eth)

theorem supplied_width_lower (eth : ETH M) :
    WidthExcluded M pathOrder csize (fun z => pathParam (pathOrder z)) ∧
    WidthExcluded M pathOrder csize (fun z => treeParam (pathOrder z)) :=
  (supplied_lower (thin_lower eth)).2

end HasseJump.Thin.SAT
