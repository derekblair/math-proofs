import MathProofs.HasseJump.CountTargetInput

/-! # Numerical preparation from the order and signed binary weights -/

namespace HasseJump.CountProgram.Targets
open HasseTreedepth Param
open Frontier.Transfer.Traversal

theorem pts_accepted {M : CostModel} : PTS M fun y : WithSpace => accepted y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have p := x.fst'.comp pts_posetCode
  have n := p.comp pts_N
  have g := p.comp pts_coverRows
  have l := pts_journal n g x.snd'.fst' x.snd'.snd' v.snd'
    (fun y => y.property) (fun y => shape_cover y.val.1.val.1.code)
    (fun y => accepted_fits y.val.1)
  exact (n.pair (g.pair l)).comp pts_collectRows

theorem accepted_time (M : CostModel) :
    ∃ time, M.Runs accepted time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have d : PTS M fun x : Input => universeIndex x.val.2.1 :=
    (((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  exact Frontier.unpadPower (f := accepted) (d.add (PTS.const 4))
    (((PTS.const 2).mul d).add (PTS.const 4)) pts_accepted

abbrev Source := Poset × Weights

private def extent (x : Source) := x.1.code.N + csize x.2

private theorem input_size : PolyIn (fun x : Source => csize x) extent := by
  have self : PolyIn extent extent := PolyIn.self
  have n : PolyIn (fun x : Source => x.1.code.N) extent :=
    self.mono fun _ => Nat.le_add_right _ _
  have order := PolyIn.comp (f := fun x : Source => x.1) polyIn_csize_posets n
  refine ((order.add self).add (PolyIn.const 1)).mono fun x => ?_
  change csize x.1 + csize x.2 + 1 ≤ csize x.1 + extent x + 1
  exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.le_add_left _ _) _)

private theorem automatic_cost (M : CostModel) :
    ∃ time, M.Runs (fun x : Source => generate x.1 x.2) time ∧
      PolyIn time (fun x => Q (universeIndex (treewidth (HasseAdj x.1.code.rel))) + extent x) := by
  have n : PTS M fun x : Source => x.1.code.N := PTS.fst.comp (pts_posetCode.comp pts_N)
  exact accepted_poly (accepted_time M) PTS.fst ((n.pair PTS.snd).comp pts_clipped) input_size

/-- The width occurs only in the estimate. The sign bits and the lengths
of all supplied magnitudes are charged, including high zero padding. -/
theorem generate_time (M : CostModel) :
    ∃ (time : Source → ℕ) (C e : ℕ), M.Runs (fun x : Source => generate x.1 x.2) time ∧
      ∀ x, time x ≤ C * (Guarded.factor x.1 * (x.1.code.N + csize x.2 + 1))^e := by
  obtain ⟨t,C,e,run,h⟩ := product_time (automatic_cost M)
  refine ⟨t,C,e,run,fun x => (h x).trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (width_factor (treewidth (HasseAdj x.1.code.rel)))) _)

end HasseJump.CountProgram.Targets
