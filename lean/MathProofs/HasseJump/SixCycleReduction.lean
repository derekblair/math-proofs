import MathProofs.HasseJump.Relabel
import MathProofs.HasseJump.SixCycleCode

/-! # Transport of the six-cycle objective and width to coded orders -/

namespace HasseJump
open Finset HasseTreedepth Param

namespace SixCycle
open URMTreewidth

/-- Undo the offset using truncated subtraction, including when n = m = 0. -/
def decode (r : Raw) (j : ℕ) := j - (r.1 + 2 * r.2.length - 1)

namespace Instance
variable (x : Instance)

theorem target_order : x.target.IsPoset :=
  PosetCode.isPoset_of_equiv (P := x.target) x.numbering.symm x.rel_target

theorem target_height : x.target.height ≤ 2 :=
  PosetCode.height_le_of_equiv (P := x.target) x.numbering.symm x.rel_target (height x.graph)

def reduce : ShortOrder := ⟨⟨x.target,x.target_order⟩,x.target_height⟩

theorem target_size : x.reduce.val.code.N = 2 * x.n + 4 * x.edges.length := by
  change 2 * (x.n + 2 * x.edges.length) = _
  omega

noncomputable def sourceWidth := treewidth x.graph.underlying.Adj

theorem target_width :
    treewidth (HasseAdj x.reduce.val.code.rel) ≤ max (2 * x.sourceWidth + 1) 7 := by
  apply Nat.sInf_le (s := {t | TreewidthLE (HasseAdj x.target.rel) t})
  refine treewidthLE_comap (H := HasseAdj x.target.rel) x.numbering.symm ?_ (width x.graph (treewidth_attained _))
  intro a b h
  exact h.imp (covers_comap x.numbering.symm x.rel_target).mp
    (covers_comap x.numbering.symm x.rel_target).mp

theorem target_bumps :
    maxBumps (R := x.target.rel) univ = maxInducedDAG x.graph + 2 * x.edges.length := by
  have eq := maxBumps_equiv (R := x.target.rel) (S := rel x.graph) x.numbering.symm x.rel_target
  rw [← eq,max_bumps,x.arc_count]

theorem target_jump :
    jumpNumber x.reduce.val = x.n + 2 * x.edges.length + dfvs x.graph - 1 := by
  have le : maxInducedDAG x.graph ≤ x.n := by
    obtain ⟨U,_,eq⟩ := exists_inducedDAG_eq_maxInducedDAG x.graph
    rw [← eq]
    simpa only [Fintype.card_fin] using card_le_univ U
  unfold jumpNumber
  rw [target_size]
  change _ - maxBumps (R := x.target.rel) univ = _
  rw [target_bumps,dfvs,Fintype.card_fin]
  omega

theorem decode_jump : decode x.raw (jumpNumber x.reduce.val) = dfvs x.graph := by
  rw [target_jump]
  simp only [decode,raw,List.length_map,dfvs,Fintype.card_fin]
  omega

end Instance
end SixCycle
end HasseJump
