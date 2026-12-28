import MathProofs.HasseJump.BagShort
import MathProofs.HasseJump.SolutionVerdict

/-! # The least pair of values in passing messages

The producer's list can be paired with a minimum-width tape while
retaining the same first successful guess. The tape is existential.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param

variable (P : Poset)

theorem reportBit_attained :
    let b := treewidth (HasseAdj P.code.rel)
    ∃ w : BagTree.Tape, w.length = 2*P.code.N+1 ∧
      reportBit P (guess P.code,b,w) = true := by
  obtain ⟨w,len,check⟩ := BagTree.attained P
  rw [BagTree.inspectWidth_eq] at check
  have upper : treewidth (HasseAdj P.code.rel) ≤ 5*(guess P.code+1) :=
    (decompose_bounds P).2.1.trans (decompose_bounds P).2.2.1
  refine ⟨w,len,?_⟩
  rw [reportBit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,firstBit_iff]
  exact ⟨check,⟨(guess_spec P).1,upper,len.le⟩,rfl⟩

theorem least_report_width :
    IsLeast {b | ∃ t w, reportBit P (t,b,w) = true} (treewidth (HasseAdj P.code.rel)) := by
  obtain ⟨w,_,ok⟩ := reportBit_attained P
  refine ⟨⟨_,w,ok⟩,?_⟩
  rintro b ⟨t,tape,h⟩
  exact (reportBit_bounds P h).2

theorem joint_attainment :
    ∃ s : Solution, verdict P s = (true,true) ∧ s.1 = jumpResult P ∧
      s.2.1 = guess P.code ∧ s.2.2.1 = treewidth (HasseAdj P.code.rel) ∧
      s.2.2.2.length = 2*P.code.N+1 := by
  obtain ⟨w,len,ok⟩ := reportBit_attained P
  let s : Solution := (jumpResult P,guess P.code,treewidth (HasseAdj P.code.rel),w)
  have valid : solutionBit P s = true := by
    rw [solutionBit,Bool.and_eq_true]
    exact ⟨jumpResult_checked P,ok⟩
  refine ⟨s,?_,rfl,rfl,rfl,len⟩
  rw [verdict_eq,valid]
  have eq : s.1.1 = (solution P).1.1 := rfl
  rw [decide_eq_true eq] <;> rfl

/-- The product order compares jump counts and measured widths separately. -/
theorem least_pair :
    IsLeast {p : ℕ × ℕ | ∃ s : Solution, solutionBit P s = true ∧ p = (s.1.1,s.2.2.1)}
      ((jumpResult P).1,treewidth (HasseAdj P.code.rel)) := by
  obtain ⟨s,h,list,_,width,_⟩ := joint_attainment P
  rw [verdict_eq] at h
  have valid : solutionBit P s = true := (Prod.mk.inj h).1
  refine ⟨⟨s,valid,by rw [list,width]⟩,?_⟩
  rintro p ⟨a,ha,rfl⟩
  have b := solutionBit_bounds P ha
  exact ⟨b.1,b.2.2⟩

end HasseJump.Frontier.Transfer.Traversal
