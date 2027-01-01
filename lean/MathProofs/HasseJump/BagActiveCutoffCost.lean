import MathProofs.HasseJump.BagActiveCutoff

/-! # The width-only time bound for guarded joint recovery

The budget is a fixed power of the computed width allowance times a
fixed power of the vertex count plus one. Even if both sides of the
test are charged, the rejected exact branch processes only an empty order.
-/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param
open Transfer.Traversal hiding allowance report pts_report

theorem pts_report {M : CostModel} (d : ℕ) : PTS M fun y : WithSpace => report d y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have n := (x.fst'.comp pts_posetCode).comp pts_N
  have m := PTS.length' (x.fst'.comp pts_vertices)
  have b := (pts_budget_power (M := M) d).mul ((n.add (PTS.const 1)).pow d)
  have check := PTS.le' (PTS.const 1) ((b.pair m).comp pts_thirds)
  have p : PTS M fun y : WithSpace => bounded d y.val.1 :=
    PTS.cond' check x.fst' (PTS.const (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))
  have power : PolyIn (fun y : WithSpace => 3^(vertices (bounded d y.val.1)).length) csize :=
    b.2.mono fun y => (bounded_power d y.val.1).trans (by rw [csize_nat]; exact Nat.le_succ _)
  exact PTS.cond' check (x.snd'.fst'.pair (pts_bestTape p power)) pts_bagReport

variable (M : CostModel) (d : ℕ)

theorem report_time :
    ∃ time, M.Runs (report d) time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have i : PTS M fun x : Input => universeIndex x.val.2.1 :=
    (((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  exact Frontier.unpadPower (f := report d) (i.add (PTS.const 4))
    (((PTS.const 2).mul i).add (PTS.const 4)) (pts_report d)

theorem guarded_time :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs (guarded d) time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E := by
  obtain ⟨u,A,i,left,hu⟩ := jumpResult_time M
  obtain ⟨v,B,j,right,hv⟩ := product_time
    (accepted_poly (report_time M d) (P := fun P : Poset => P)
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

theorem fpt_guarded : FPTComputable M jumpProblem (guarded d) := by
  obtain ⟨time,C,E,run,bound⟩ := guarded_time M d
  refine ⟨time,run,fun w => C * ((w+2)^(73*(w+1)))^E,E,fun P => ?_⟩
  simpa only [jumpProblem,mul_pow,Nat.mul_assoc] using bound P

theorem exact_on (A : Poset → Prop) (h : ∀ P, A P → fits d P) :
    FPTComputable M jumpProblem (guarded d) ∧
      ∀ P, A P → (guarded d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  refine ⟨fpt_guarded M d,fun P hp => ?_⟩
  rw [(fits_exact d P (h P hp)).2]
  exact least_eq P

end HasseJump.Frontier.Exact.Active
