import MathProofs.HasseJump.BagCutoff
import MathProofs.HasseJump.BagMinimumCost

/-! # Paying for the cutoff even when the exact table would be too large -/

namespace HasseJump.Frontier.Exact
open HasseTreedepth Param Transfer.Traversal

variable {M : CostModel}

theorem pts_thirds : PTS M fun x : ℕ × ℕ => thirds x.1 x.2 := by
  have step : PTS M fun q : Unit × ℕ × ℕ => q.2.1 / 3 := PTS.snd.fst'.div (PTS.const 3)
  have b : PTS M fun x : ℕ × ℕ => x.1 := PTS.fst
  refine pts_foldl_gen step (PTS.const ()) b (PTS.range' PTS.snd) b.2 ?_
  intro x j _
  rw [List.take_range]
  change csize (thirds x.1 (min j x.2)) ≤ csize x.1
  rw [thirds_eq,csize_nat,csize_nat]
  exact Nat.succ_le_succ (Nat.div_le_self _ _)

private theorem pts_budget : PTS M fun y : WithSpace => Q (universeIndex y.val.1.val.2.1) := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have d : PTS M fun y : WithSpace => universeIndex y.val.1.val.2.1 :=
    (((PTS.const 5).mul (x.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  have step : PTS M fun q : ℕ × ℕ × ℕ => q.2.1 * q.1 := PTS.snd.fst'.mul PTS.fst
  have run : PTS M fun y : WithSpace =>
      powF (universeIndex y.val.1.val.2.1 + 4) (2*universeIndex y.val.1.val.2.1 + 4) := by
    refine pts_foldl_gen step (d.add (PTS.const 4)) (PTS.const 1)
      (PTS.range' (((PTS.const 2).mul d).add (PTS.const 4))) v.snd'.2 ?_
    intro y j _
    let i := universeIndex y.val.1.val.2.1
    rw [List.take_range]
    change csize (powF (i+4) (min j (2*i+4))) ≤ csize y.val.2
    rw [powF_eq,csize_nat,csize_nat]
    exact Nat.succ_le_succ ((Nat.pow_le_pow_right (by omega : 0 < i+4)
      (min_le_right j (2*i+4))).trans y.property)
  exact run.of_eq fun _ => (powF_eq _ _).symm

theorem pts_budget_power (d : ℕ) :
    PTS M fun y : WithSpace => Q (universeIndex y.val.1.val.2.1)^d :=
  (pts_budget (M := M)).pow d

theorem pts_improve : PTS M fun y : WithSpace => improve y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have n := (x.fst'.comp pts_posetCode).comp pts_N
  have test := PTS.le' (PTS.const 1) ((pts_budget.pair n).comp pts_thirds)
  have target : PTS M fun y : WithSpace => boundedOrder y.val.1 :=
    PTS.cond' test x.fst' (PTS.const (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))
  have power : PolyIn (fun y : WithSpace => 3^(boundedOrder y.val.1).code.N) csize :=
    v.snd'.2.mono fun y => (boundedOrder_power y.val.1).trans
      (y.property.trans (by rw [csize_nat]; exact Nat.le_succ _))
  exact PTS.cond' test (x.snd'.fst'.pair (pts_minimum_of_power target power)) pts_bagReport

theorem improve_time (M : CostModel) :
    ∃ time, M.Runs improve time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have d : PTS M fun x : Input => universeIndex x.val.2.1 :=
    (((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  exact Frontier.unpadPower (f := improve) (d.add (PTS.const 4))
    (((PTS.const 2).mul d).add (PTS.const 4)) pts_improve

end HasseJump.Frontier.Exact
