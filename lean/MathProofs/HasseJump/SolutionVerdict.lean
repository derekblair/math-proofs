import MathProofs.HasseJump.BagInspectCost
import MathProofs.HasseJump.SolutionReview

/-! # Checking both received reports with one reference solution

The reference provides just two scalars for comparison. Neither an
optimal list nor a valid tree has to agree with the reference choices.
-/

namespace HasseJump.Frontier.Transfer.Traversal
open HasseTreedepth Param Finset

variable (P : Poset)

/-- Test the numerical fields against a previously computed guess. -/
def matchReport (a : BagReport) (g : ℕ) : Bool :=
  BagTree.inspectWidth P a.2.1 a.2.2 &&
    ((decide (a.1 ≤ a.2.1) && (decide (a.2.1 ≤ 5*(a.1+1)) &&
      decide (a.2.2.length ≤ 2*P.code.N+1))) && decide (a.1 = g))

theorem matchReport_eq (a : BagReport) :
    matchReport P a (solution P).2.1 = reportBit P a := by
  apply Bool.eq_iff_iff.mpr
  change matchReport P a (guess P.code) = true ↔ _
  simp only [matchReport,BagTree.inspectWidth_eq,Bool.and_eq_true,decide_eq_true_eq,
    reportBit,firstBit_iff]

def assess (s ref : Solution) : Bool × Bool :=
  let ok := WitnessRows.inspectList P s.1 && matchReport P s.2 ref.2.1
  (ok,ok && decide (s.1.1 = ref.1.1))

/-- First bit for a valid message, second for one with an optimal list. -/
def verdict (s : Solution) : Bool × Bool := assess P s (solution P)

theorem verdict_eq (s : Solution) :
    verdict P s = (solutionBit P s,solutionBit P s && decide (s.1.1 = (solution P).1.1)) := by
  simp only [verdict,assess,WitnessRows.inspectList_eq,matchReport_eq,solutionBit]

theorem verdict_optimal_iff (s : Solution) :
    (verdict P s).2 = true ↔ reportBit P s.2 = true ∧
      ∃ v ∈ minJumpExts (R := P.code.rel) univ,
        s.1.2 = v.map Fin.val ∧ s.1.1 = jumps (R := P.code.rel) v := by
  rw [verdict_eq]
  change (solutionBit P s && decide (s.1.1 = (jumpResult P).1)) = true ↔ _
  rw [solutionBit,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,← optimal_witness_iff P s.1]
  exact ⟨fun ⟨⟨w,r⟩,e⟩ => ⟨r,w,e⟩,fun ⟨r,w,e⟩ => ⟨⟨w,r⟩,e⟩⟩

theorem verdict_solution : verdict P (solution P) = (true,true) := by
  rw [verdict_eq,solution_checked]
  simp

variable {M : CostModel}

theorem pts_matchReport : PTS M fun x : (Poset × BagReport) × ℕ =>
    matchReport x.1.1 x.1.2 x.2 := by
  have n : PTS M fun x : (Poset × BagReport) × ℕ => x.1.1.code.N :=
    (PTS.fst.fst'.comp pts_posetCode).comp pts_N
  have a : PTS M fun x : (Poset × BagReport) × ℕ => x.1.2 := PTS.fst.snd'
  have bags := (PTS.fst.fst'.pair a.snd').comp BagTree.pts_inspectWidth
  have lo := PTS.le' a.fst' a.snd'.fst'
  have hi := PTS.le' a.snd'.fst' ((PTS.const 5).mul (a.fst'.add (PTS.const 1)))
  have lim := PTS.le' (PTS.length' a.snd'.snd') (((PTS.const 2).mul n).add (PTS.const 1))
  exact bags.and' ((lo.and' (hi.and' lim)).and' (PTS.eq' a.fst' PTS.snd))

theorem pts_assess : PTS M fun x : (Poset × Solution) × Solution =>
    assess x.1.1 x.1.2 x.2 := by
  have a : PTS M fun x : (Poset × Solution) × Solution => x.1.2 := PTS.fst.snd'
  have list := (PTS.fst.fst'.pair a.fst').comp WitnessRows.pts_inspectList
  have bags := ((PTS.fst.fst'.pair a.snd').pair PTS.snd.snd'.fst').comp pts_matchReport
  have ok := list.and' bags
  exact ok.pair (ok.and' (PTS.eq' a.fst'.fst' PTS.snd.fst'.fst'))

end HasseJump.Frontier.Transfer.Traversal
