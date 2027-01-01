import MathProofs.HasseJump.BagPowerRange

/-! # Paying for both branches, with the exponent fixed outside the input -/

namespace HasseJump.Frontier.Exact.Power
open HasseTreedepth Param
open Transfer.Traversal hiding solve solve_eq solve_time fpt_solve

theorem pts_output {M : CostModel} (d : ℕ) : PTS M fun y : WithSpace => output d y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have n := (x.fst'.comp pts_posetCode).comp pts_N
  have b := pts_budget_power (M := M) d
  have test := PTS.le' (PTS.const 1) ((b.pair n).comp pts_thirds)
  have p : PTS M fun y : WithSpace => target d y.val.1 :=
    PTS.cond' test x.fst' (PTS.const (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))
  have power : PolyIn (fun y : WithSpace => 3^(target d y.val.1).code.N) csize :=
    b.2.mono fun y => (target_bound d y.val.1).trans (by rw [csize_nat]; exact Nat.le_succ _)
  exact PTS.cond' test (x.snd'.fst'.pair (pts_minimum_of_power p power)) pts_bagReport

variable (M : CostModel) (d : ℕ)

theorem output_time :
    ∃ time, M.Runs (output d) time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have i : PTS M fun x : Input => universeIndex x.val.2.1 :=
    (((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  exact Frontier.unpadPower (f := output d) (i.add (PTS.const 4))
    (((PTS.const 2).mul i).add (PTS.const 4)) (pts_output d)

theorem solve_time :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs (solve d) time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E := by
  obtain ⟨u,A,i,left,hu⟩ := jumpResult_time M
  obtain ⟨v,B,j,right,hv⟩ := product_time
    (accepted_poly (output_time M d) (P := fun P : Poset => P)
      (W := fun _ => []) (D := fun P => P.code.N) PTS.ident (PTS.const []) polyIn_csize_posets)
  refine ⟨fun P => u P + v P,A+B,i+j,M.pair left right,fun P => ?_⟩
  let w := treewidth (HasseAdj P.code.rel)
  let b := (Q (universeIndex w) + 1) * (P.code.N+1)
  have pos : 0 < b := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have le : b ≤ (w+2)^(73*(w+1)) * (P.code.N+1) := Nat.mul_le_mul_right _ (width_factor w)
  refine le_trans ?_ (Nat.mul_le_mul_left (A+B) (Nat.pow_le_pow_left le (i+j)))
  rw [add_mul]
  exact Nat.add_le_add
    ((hu P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_right i j))))
    ((hv P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_add_left j i))))

theorem fpt_solve : FPTComputable M jumpProblem (solve d) := by
  obtain ⟨time,C,E,run,bound⟩ := solve_time M d
  refine ⟨time,run,fun w => C * ((w+2)^(73*(w+1)))^E,E,fun P => ?_⟩
  simpa only [jumpProblem,mul_pow,Nat.mul_assoc] using bound P

theorem exact_family (A : Poset → Prop) (h : ∀ P, A P → region d P) :
    FPTComputable M jumpProblem (solve d) ∧
      ∀ P, A P → (solve d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  refine ⟨fpt_solve M d,fun P hp => ?_⟩
  rw [(region_exact d P (h P hp)).2]
  exact (minimum_spec P).1

end HasseJump.Frontier.Exact.Power
