import MathProofs.HasseJump.BagDistrictGuard

/-! # Time for both branches and the division test -/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param
open Transfer.Traversal hiding report pts_report
open Slices (ceiling)

theorem pts_shrink {M : CostModel} {A : Type} [Code A] {B D E : A → ℕ}
    (b : PTS M B) (a : PTS M D) (e : PTS M E) :
    PTS M fun x => shrink (B x) (D x) (E x) := by
  have step : PTS M fun q : ℕ × ℕ × ℕ => q.2.1 / q.1 := PTS.snd.fst'.div PTS.fst
  refine pts_foldl_gen step a b (PTS.range' e) b.2 ?_
  intro x j _
  rw [List.take_range]
  change csize (shrink (B x) (D x) (min j (E x))) ≤ csize (B x)
  rw [shrink_eq,csize_nat,csize_nat]
  exact Nat.succ_le_succ (Nat.div_le_self _ _)

theorem pts_report {M : CostModel} (K d : ℕ) :
    PTS M fun y : WithSpace => report K d y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have n := (x.fst'.comp pts_posetCode).comp pts_N
  have m := x.fst'.comp Blocks.pts_largest
  have c : PTS M fun y : WithSpace => ceiling y.val.1.val.2.1 :=
    (PTS.const 5).mul (x.snd'.fst'.add (PTS.const 1))
  have q : PTS M fun y : WithSpace => Q (universeIndex y.val.1.val.2.1) :=
    (pts_budget_power (M := M) 1).of_eq fun _ => (pow_one _).symm
  have b := ((q.add n).add (PTS.const 1)).pow d
  have ok := PTS.le' (PTS.const 1) (pts_shrink b (m.add (PTS.const 1)) (c.add (PTS.const 1)))
  have p : PTS M fun y : WithSpace => bounded d y.val.1 :=
    PTS.cond' ok x.fst' (PTS.const (⟨PosetCode.empty,PosetCode.isPoset_empty⟩ : Poset))
  have power : PolyIn (fun y : WithSpace =>
      (Blocks.largest (bounded d y.val.1)+1)^(ceiling y.val.1.val.2.1+1)) csize :=
    b.2.mono fun y => (bounded_power d y.val.1).trans (by rw [csize_nat]; exact Nat.le_succ _)
  exact PTS.cond' ok (x.snd'.fst'.pair (pts_bestTape p c power)) (Slices.pts_adaptiveReport K d)

variable (M : CostModel) (K d : ℕ)

theorem report_time :
    ∃ time, M.Runs (report K d) time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have i : PTS M fun x : Input => universeIndex x.val.2.1 :=
    (((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  exact Frontier.unpadPower (f := report K d) (i.add (PTS.const 4))
    (((PTS.const 2).mul i).add (PTS.const 4)) (pts_report K d)

theorem guarded_time :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs (guarded K d) time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E := by
  obtain ⟨u,A,i,left,hu⟩ := jumpResult_time M
  obtain ⟨v,B,j,right,hv⟩ := product_time
    (accepted_poly (report_time M K d) (P := fun P : Poset => P)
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

theorem fpt_guarded : FPTComputable M jumpProblem (guarded K d) := by
  obtain ⟨time,C,E,run,bound⟩ := guarded_time M K d
  refine ⟨time,run,fun w => C * ((w+2)^(73*(w+1)))^E,E,fun P => ?_⟩
  simpa only [jumpProblem,mul_pow,Nat.mul_assoc] using bound P

end HasseJump.Frontier.Exact.District
