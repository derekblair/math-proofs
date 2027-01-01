import MathProofs.HasseJump.BagSlicesRun

/-! # Exactness on every fixed initial interval of widths

The cutoff is independent of the component budget. Above it, retain
the preceding report unchanged, including all its exact cases.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param
open Transfer.Traversal hiding report pts_report

def report (K d : ℕ) (x : Input) : BagReport :=
  bif decide (least x.val.1 K ≤ K) then (x.val.2.1,bestTape x.val.1 K)
  else Blocks.report d x

def guarded (K d : ℕ) (P : Poset) : Solution :=
  (jumpResult P,report K d (selectInput P []))

theorem guarded_eq (K d : ℕ) (P : Poset) :
    guarded K d P = bif decide (least P K ≤ K) then joint P K else Blocks.guarded d P := by
  change (jumpResult P,bif decide (least P K ≤ K) then
    (guess P.code,bestTape P K) else Blocks.report d (selectInput P [])) = _
  cases decide (least P K ≤ K) <;> rfl

theorem exact_of_le (K d : ℕ) (P : Poset) (h : treewidth (HasseAdj P.code.rel) ≤ K) :
    (guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      (guarded K d P).2.2.2.length = 2*P.code.N+1 := by
  rw [guarded_eq,decide_eq_true ((enabled_iff P K).mpr h)]
  exact (joint_spec P K h).2.2.2

theorem guarded_spec (K d : ℕ) (P : Poset) :
    let s := guarded K d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (Blocks.guarded d P).2.2.1 := by
  obtain ⟨v,j,g,_⟩ := Blocks.guarded_spec d P
  rw [guarded_eq]
  cases e : decide (least P K ≤ K) with
  | false => exact ⟨v,j,g,le_rfl⟩
  | true =>
    have bound := (enabled_iff P K).mp (of_decide_eq_true e)
    obtain ⟨ok,_,_,eq,_⟩ := joint_spec P K bound
    rw [verdict_eq] at v
    have pass : solutionBit P (Blocks.guarded d P) = true := (Prod.mk.inj v).1
    exact ⟨ok,rfl,rfl,eq.le.trans (solutionBit_bounds P pass).2.2⟩

theorem preserves_exact (K d : ℕ) (P : Poset)
    (h : (Blocks.guarded d P).2.2.1 = treewidth (HasseAdj P.code.rel)) :
    (guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  by_cases le : treewidth (HasseAdj P.code.rel) ≤ K
  · exact (exact_of_le K d P le).1
  rw [guarded_eq,decide_eq_false (fun m => le ((enabled_iff P K).mp m))]
  exact h

theorem pts_report {M : CostModel} (K d : ℕ) :
    PTS M fun y : WithSpace => report K d y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have n := (x.fst'.comp pts_posetCode).comp pts_N
  have b := (n.add (PTS.const 1)).pow (K+1)
  have a := pts_bestTape x.fst' (PTS.const K) (b.2.mono fun _ => by simp)
  exact PTS.cond' (PTS.le' a.fst' (PTS.const K)) (x.snd'.fst'.pair a) (Blocks.pts_report d)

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

end HasseJump.Frontier.Exact.Slices
