import MathProofs.HasseJump.BagGrowthQueries

/-! # The residual decision problem and simultaneous optimum recovery

The threshold K is arbitrary and fixed. The costed equivalence
requires no decision performance outside the residual promise.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Growth
open HasseTreedepth Param Transfer.Traversal

variable {M : CostModel} {d : Input → Bool}

def Joint (M : CostModel) : Prop :=
  ∃ solve : Poset → Solution, FPTComputable M jumpProblem solve ∧
    ∀ P, verdict P (solve P) = (true,true) ∧
      (solve P).2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      (solve P).2.2.2.length = 2*P.code.N+1 ∧
      ∀ a : Solution, solutionBit P a = true →
        (solve P).1.1 ≤ a.1.1 ∧ (solve P).2.2.1 ≤ a.2.2.1

theorem of_joint (h : Joint M) : FPT M problem := by
  obtain ⟨solve,cost,spec⟩ := h
  have pass : Passes solve := fun P => (spec P).1
  have ok : Answers (compareWidth solve) := by
    intro q
    rw [compareWidth,decide_eq_true_eq,(spec q.val.2.val).2.1] <;> rfl
  obtain ⟨b,_,run,time⟩ := comparison_time pass cost
  exact problem_of_time (b := b) ok run time

def decideAll (ok : Answers d) (q : Question) :=
  bif decide (2 ≤ q.1) then check ok q else decide (Atoms.least q.2.val 1 ≤ q.1)

theorem decideAll_iff (ok : Answers d) (q : Question) :
    decideAll ok q = true ↔ TreewidthLE (HasseAdj q.2.val.code.rel) q.1 := by
  by_cases room : 2 ≤ q.1
  · rw [decideAll,decide_eq_true room,Bool.cond_true]
    exact correct ok q.1 room q.2
  rw [decideAll,decide_eq_false room,Bool.cond_false,decide_eq_true_eq,
    Atoms.least_eq,← actual_iff,actual]
  omega

theorem decision_time {b : ℕ → ℕ} {t : Input → ℕ} (ok : Answers d) (mono : Monotone b)
    (run : M.Runs d t) (cost : PolyIn t (fun q => b q.val.1 + csize q)) :
    ∃ u, M.Runs (decideAll ok) u ∧ PolyIn u (fun q => b (max 2 q.1) + csize q) := by
  obtain ⟨_,solve,hs⟩ := check_time ok mono run cost
  have large : PTS M fun q : Question => decide (2 ≤ q.1) :=
    PTS.le' (PTS.const 2) PTS.fst
  have small : PTS M fun q : Question => decide (Atoms.least q.2.val 1 ≤ q.1) :=
    PTS.le' (pts_source.comp pts_local) PTS.fst
  obtain ⟨_,test,ht⟩ := large.1
  obtain ⟨_,base,hb⟩ := small.1
  have raw : PolyIn (fun q : Question => csize q) (fun q => b (max 2 q.1) + csize q) :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  exact ⟨_,M.branch test solve base,
    ((PolyIn.comp (f := id) ht raw).add hs).add (PolyIn.comp (f := id) hb raw)⟩

theorem to_decision (h : FPT M problem) : FPT M Writer.decision := by
  obtain ⟨d,valid,t,run,f,e,lim⟩ := h
  have ok : Answers d := valid
  have mono : Monotone (Param.sup f) := by
    intro i j le
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ le))
  have fee : PolyIn t (fun q : Input => Param.sup f q.val.1 + csize q) := by
    refine ⟨1,e+1,fun q => ?_⟩
    dsimp only
    rw [one_mul,pow_succ',Nat.add_assoc]
    refine (lim q).trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left ?_ _))
    · exact (Param.le_sup f (le_refl q.val.1)).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _
  obtain ⟨u,machine,cost⟩ := decision_time ok mono run fee
  exact ⟨decideAll ok,decideAll_iff ok,u,machine,
    budget_bound (p := Prod.fst) (b := fun k => Param.sup f (max 2 k)) cost⟩

theorem decision_iff (K : ℕ) : FPT M Writer.decision ↔ FPT M (tail K) :=
  ⟨fun h => to_tail K (of_joint (Writer.from_decision h)),
    fun h => to_decision (of_tail K h)⟩

theorem joint_iff (K : ℕ) : Joint M ↔ FPT M (tail K) :=
  ⟨fun h => to_tail K (of_joint h),
    fun h => Writer.from_decision ((decision_iff K).mpr h)⟩

end HasseJump.Frontier.Exact.Incidence.Coded.Growth
