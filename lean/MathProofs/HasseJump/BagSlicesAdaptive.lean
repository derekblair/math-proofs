import MathProofs.HasseJump.BagSlicesTime

/-! # Spending the automatic allowance on exact width

In addition to every fixed initial interval of widths, one machine
can cover orders of size polynomial in their actual width. Neither
the test nor the search receives this width.
-/

namespace HasseJump.Frontier.Exact.Slices
open HasseTreedepth Param
open Transfer.Traversal hiding report pts_report

def limit (K d t n : ℕ) :=
  bif decide (n+1 ≤ (universeIndex t + 4)^d) then ceiling t else K

theorem limit_power (K d t n : ℕ) :
    (n+1)^(limit K d t n + 1) ≤ Q (universeIndex t)^d + (n+1)^(K+1) := by
  unfold limit
  cases e : decide (n+1 ≤ (universeIndex t + 4)^d) with
  | false => exact Nat.le_add_left _ _
  | true =>
    refine le_trans ?_ (Nat.le_add_right _ _)
    change (n+1)^(ceiling t+1) ≤ Q (universeIndex t)^d
    refine (Nat.pow_le_pow_left (of_decide_eq_true e) _).trans ?_
    rw [Q,← pow_mul,← pow_mul,Nat.mul_comm d]
    apply Nat.pow_le_pow_right (by omega : 0 < universeIndex t + 4)
    exact Nat.mul_le_mul_right d (by unfold ceiling universeIndex; omega)

def adaptive (K d : ℕ) (P : Poset) :=
  guarded (limit K d (guess P.code) P.code.N) d P

theorem adaptive_spec (K d : ℕ) (P : Poset) :
    let s := adaptive K d P
    verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 ≤ (Blocks.guarded d P).2.2.1 :=
  guarded_spec _ d P

theorem adaptive_exact (K d : ℕ) (P : Poset)
    (h : treewidth (HasseAdj P.code.rel) ≤ K ∨
      P.code.N+1 ≤ (treewidth (HasseAdj P.code.rel)+6)^d) :
    (adaptive K d P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      (adaptive K d P).2.2.2.length = 2*P.code.N+1 := by
  have upper : treewidth (HasseAdj P.code.rel) ≤ ceiling (guess P.code) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  unfold adaptive
  apply exact_of_le
  unfold limit
  by_cases fit : P.code.N+1 ≤ (universeIndex (guess P.code) + 4)^d
  · rw [decide_eq_true fit]
    exact upper
  rw [decide_eq_false fit]
  refine h.resolve_right fun small => fit (small.trans (Nat.pow_le_pow_left ?_ _))
  unfold ceiling at upper
  unfold universeIndex
  omega

theorem adaptive_preserves (K d : ℕ) (P : Poset)
    (h : (guarded K d P).2.2.1 = treewidth (HasseAdj P.code.rel)) :
    (adaptive K d P).2.2.1 = treewidth (HasseAdj P.code.rel) := by
  unfold adaptive limit
  cases decide (P.code.N+1 ≤ (universeIndex (guess P.code)+4)^d)
  · exact h
  · exact (exact_of_le (ceiling (guess P.code)) d P
      ((decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1)).1

def adaptiveReport (K d : ℕ) (x : Input) :=
  report (limit K d x.val.2.1 x.val.1.code.N) d x

theorem pts_adaptiveReport {M : CostModel} (K d : ℕ) :
    PTS M fun y : WithSpace => adaptiveReport K d y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have n := (x.fst'.comp pts_posetCode).comp pts_N
  have u := (PTS.const 5).mul (x.snd'.fst'.add (PTS.const 1))
  have bound := (((u.add (PTS.const 1)).add (PTS.const 1)).add (PTS.const 4)).pow d
  have cap : PTS M fun y : WithSpace => limit K d y.val.1.val.2.1 y.val.1.val.1.code.N :=
    PTS.cond' (PTS.le' (n.add (PTS.const 1)) bound) u (PTS.const K)
  have large := (pts_budget_power (M := M) d).add ((n.add (PTS.const 1)).pow (K+1))
  have a := pts_bestTape x.fst' cap (large.2.mono fun y =>
    (limit_power K d y.val.1.val.2.1 y.val.1.val.1.code.N).trans
      (by rw [csize_nat]; exact Nat.le_succ _))
  exact PTS.cond' (PTS.le' a.fst' cap) (x.snd'.fst'.pair a) (Blocks.pts_report d)

variable (M : CostModel) (K d : ℕ)

theorem adaptiveReport_time :
    ∃ time, M.Runs (adaptiveReport K d) time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have i : PTS M fun x : Input => universeIndex x.val.2.1 :=
    (((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1)
  exact Frontier.unpadPower (f := adaptiveReport K d) (i.add (PTS.const 4))
    (((PTS.const 2).mul i).add (PTS.const 4)) (pts_adaptiveReport K d)

theorem adaptive_time :
    ∃ (time : Poset → ℕ) (C E : ℕ), M.Runs (adaptive K d) time ∧
      ∀ P,
        let w := treewidth (HasseAdj P.code.rel)
        time P ≤ C * ((w+2)^(73*(w+1)) * (P.code.N+1))^E := by
  obtain ⟨u,A,i,left,hu⟩ := jumpResult_time M
  obtain ⟨v,B,j,right,hv⟩ := product_time
    (accepted_poly (adaptiveReport_time M K d) (P := fun P : Poset => P)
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

theorem fpt_adaptive : FPTComputable M jumpProblem (adaptive K d) := by
  obtain ⟨time,C,E,run,bound⟩ := adaptive_time M K d
  refine ⟨time,run,fun w => C * ((w+2)^(73*(w+1)))^E,E,fun P => ?_⟩
  simpa only [jumpProblem,mul_pow,Nat.mul_assoc] using bound P

end HasseJump.Frontier.Exact.Slices
