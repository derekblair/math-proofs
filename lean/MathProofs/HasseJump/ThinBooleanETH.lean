import MathProofs.HasseJump.ThinBoolean
import MathProofs.HasseJump.ThinETH

/-! # The variable-count ETH premise on legal Boolean inputs -/

namespace HasseJump.Thin.ThreeSAT
open HasseTreedepth Param SixCycle

def ETH (M : CostModel) : Prop :=
  ¬ ∃ (t : Input → ℕ) (e : ℕ → ℕ) (C d : ℕ), M.Runs answer t ∧ SAT.Sublinear e ∧
    ∀ x, t x ≤ 2^e x.val.1 * (C * (size x + 1)^d)

variable {M : CostModel}

theorem machine_eth (eth : ETH M) : SAT.ETH M := by
  rintro ⟨t,e,C,d,run,small,cost⟩
  obtain ⟨a,ident⟩ := M.ident (α := Input)
  have forget : M.Runs (fun x : Input => x.val) (fun _ => a) :=
    M.recode ident (fun _ => rfl)
  apply eth
  refine ⟨_,e,a+C*20^d,2*d,M.of_eq (M.comp forget run) answer_eq,small,fun x => ?_⟩
  have one : 1 ≤ 2^e x.val.1 * (size x + 1)^(2*d) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
  have base : a ≤ a * (2^e x.val.1 * (size x + 1)^(2*d)) := by
    simpa only [mul_one] using Nat.mul_le_mul_left a one
  calc
    a + t x.val ≤ a * (2^e x.val.1 * (size x + 1)^(2*d)) +
        2^e x.val.1 * (C * (20*(size x+1)^2)^d) :=
      Nat.add_le_add base ((cost x.val).trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (code_bound x) d))))
    _ = _ := by rw [mul_pow,← pow_mul]; ring

theorem thin_lower (eth : ETH M) : ¬ BinaryTime M Grid.answer Grid.size Grid.q :=
  SAT.thin_lower (machine_eth eth)

/-- Both plain widths and all three parameters for a supplied path.
The expression conclusions include the directed input with no matrix. -/
theorem lower (eth : ETH M) :
    (¬ BinaryTime M feedback Instance.n Instance.sourceWidth) ∧
    (¬ BinaryTime M feedback Instance.n graphPath) ∧
    WidthExcluded M id vertexCount treeParam ∧
    WidthExcluded M id vertexCount pathParam ∧
    WidthExcluded M pathOrder csize supplied ∧
    WidthExcluded M pathOrder csize (fun z => pathParam (pathOrder z)) ∧
    WidthExcluded M pathOrder csize (fun z => treeParam (pathOrder z)) ∧
    (∀ d, Excluded M (volume (d := d)) width ∧ Excluded M (csize (α := Query d)) width) ∧
    Directed.Excluded M Directed.volume ∧ Directed.Excluded M csize := by
  have h := machine_eth eth
  obtain ⟨ft,fp,t,p,bags,expr,tape⟩ := SAT.width_lower h
  obtain ⟨pw,tw⟩ := SAT.supplied_width_lower h
  exact ⟨ft,fp,t,p,bags,pw,tw,expr,tape⟩

end HasseJump.Thin.ThreeSAT
