import MathProofs.HasseJump.BagClockJoint

/-! # Testing simultaneous optimality on arbitrary reports

The earlier two bits test validity and jump optimality. A single
height-two query suffices for the missing width comparison. Its
budget uses the recomputed guess, even if the message is malformed.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Review
open HasseTreedepth Param Transfer.Traversal Finset

abbrev Message := Poset × Solution
abbrev Flags := (Bool × Bool) × Bool × Bool
abbrev Request := Question × Flags

def budget (r g : ℕ) : ℕ := bif decide (r ≤ 5*(g+1)) then r-3+2 else 2

def prepare (z : Message × Solution) : Request :=
  let P := z.1.1
  let r := z.1.2.2.2.1
  ((budget r z.2.2.1,target P),assess P z.1.2 z.2,
    decide (r ≤ Atoms.least P 1),decide (3 ≤ r))

def finish (z : Bool × Flags) : (Bool × Bool) × Bool :=
  (z.2.1,z.2.1.1 && (z.2.2.1 || (z.2.2.2 && !z.1)))

def useReply (d : Question → Bool) (q : Request) := finish (d q.1,q.2)

def check (d : Question → Bool) (x : Message) :=
  useReply d (prepare (x,solution x.1))

variable {d : Question → Bool} (P : Poset) (s : Solution)

theorem budget_bound :
    2 ≤ (prepare ((P,s),solution P)).1.1 ∧
    (prepare ((P,s),solution P)).1.1 ≤ 5*(treewidth (HasseAdj P.code.rel)+1) := by
  have g := (solution_spec P).2.1
  change 2 ≤ budget s.2.2.1 (solution P).2.1 ∧
    budget s.2.2.1 (solution P).2.1 ≤ _
  unfold budget
  by_cases h : s.2.2.1 ≤ 5*((solution P).2.1+1)
  · rw [decide_eq_true h,Bool.cond_true]
    omega
  rw [decide_eq_false h,Bool.cond_false]
  omega

theorem first : (check d (P,s)).1 = verdict P s := rfl

theorem width_iff (ok : Correct d) :
    (check d (P,s)).2 = true ↔
      solutionBit P s = true ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) := by
  change ((verdict P s).1 && (decide (s.2.2.1 ≤ Atoms.least P 1) ||
    (decide (3 ≤ s.2.2.1) && !d (budget s.2.2.1 (guess P.code),target P)))) = true ↔ _
  rw [verdict_eq,Bool.and_eq_true]
  change (solutionBit P s = true ∧ _) ↔ _
  refine and_congr_right fun pass => ?_
  have le := (solutionBit_bounds P pass).2.2
  rw [solutionBit,Bool.and_eq_true] at pass
  have b := pass.2
  obtain ⟨_,⟨_,hi,_⟩,eq⟩ := (reportBit_iff P s.2).mp b
  rw [eq] at hi
  rw [budget,decide_eq_true hi,Bool.cond_true,Bool.or_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,ok (s.2.2.1-3+2) (by omega),
    target_iff P (k := s.2.2.1-3+2) (by omega),Atoms.least_eq]
  omega

theorem both_iff (ok : Correct d) :
    check d (P,s) = ((true,true),true) ↔
      solutionBit P s = true ∧ s.1.1 = (solution P).1.1 ∧
        s.2.2.1 = treewidth (HasseAdj P.code.rel) := by
  rw [Prod.ext_iff,first,width_iff P s ok,verdict_eq]
  simp only [Prod.mk.injEq,Bool.and_eq_true,decide_eq_true_eq]
  tauto

theorem dominates_iff (ok : Correct d) :
    check d (P,s) = ((true,true),true) ↔ solutionBit P s = true ∧
      ∀ a : Solution, solutionBit P a = true →
        s.1.1 ≤ a.1.1 ∧ s.2.2.1 ≤ a.2.2.1 := by
  rw [both_iff P s ok]
  refine and_congr_right fun pass => ⟨?_,?_⟩
  · rintro ⟨j,w⟩ a ha
    rw [j,w]
    exact ⟨(solutionBit_bounds P ha).1,(solutionBit_bounds P ha).2.2⟩
  intro best
  have lo := solutionBit_bounds P pass
  have hi := best (optimal P) (optimal_checked P)
  exact ⟨le_antisymm (best _ (solution_checked P)).1 lo.1,
    le_antisymm (hi.2.trans (minimum_spec P).1.le) lo.2.2⟩

theorem joint_checked (ok : Correct d) :
    check d (P,Writer.joint d P) = ((true,true),true) := by
  obtain ⟨yes,_,_,_,best⟩ := Writer.joint_spec ok P
  rw [verdict_eq] at yes
  exact (dominates_iff P _ ok).mpr ⟨(Prod.mk.inj yes).1,best⟩

/-- An unconditional instantiation. Its time is not claimed FPT. -/
def exhaustive (q : Question) := decide (Atoms.least q.2.val q.1 ≤ q.1)

theorem exhaustive_ok : Correct exhaustive := by
  intro k _ Q
  show decide (Atoms.least Q.val k ≤ k) = true ↔ TreewidthLE (HasseAdj Q.val.code.rel) k
  rw [decide_eq_true_eq,← Growth.actual_iff,Growth.actual,Atoms.least_eq]
  omega

theorem exhaustive_joint :
    check exhaustive (P,Writer.joint exhaustive P) = ((true,true),true) :=
  joint_checked P exhaustive_ok

end HasseJump.Frontier.Exact.Incidence.Coded.Review
