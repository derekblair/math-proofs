import MathProofs.HasseJump.ExpressionProbePivots
import MathProofs.HasseJump.ExpressionProbeMask
import MathProofs.HasseJump.ExpressionProbeValue

/-! # Extract both sets of tests from the same scalar value routine

A rectangular submatrix is encoded by a height-two order on the
original names. Prescribe every name in that call. Its unique side
then has the rank of the chosen prefix of columns.
-/

namespace HasseJump.Clique.Search.Probe.Numeric
open HasseTreedepth Param Finset
open Cuts.Numeric (code inside takeOut full)
open Profiles (target)

def prefixRank (f : Value) (q : Mask) :=
  f (masked q,List.range q.1.code.N,q.2.1)

def indices (f : Value) (q : Poset × List ℕ) :=
  (List.range q.1.code.N).filter fun x => !decide (x ∈ q.2) &&
    decide (prefixRank f (q.1,q.2,x) < prefixRank f (q.1,q.2,x+1))

def bases (f : Value) : Bases := fun q =>
  (indices f q,indices f (q.1,takeOut (List.range q.1.code.N) q.2))

variable {f : Value} (h : Values f)

include h

theorem prefixRank_eq (p : Poset) (S : Finset (Fin p.code.N)) (m : ℕ) :
    prefixRank f (p,code S,m) = dim (target false p) S m := by
  let r := masked (p,code S,m)
  have hit := h r univ S (subset_univ _)
  have unique := (solve_spec (G := target false r) (subset_univ S)).1
  erw [univ_inter] at unique
  erw [full,unique] at hit
  refine hit.trans (@masked_rank p.code.N (target false p) (Cuts.targetDecidable false p) S
    (target false r) (Cuts.targetDecidable false r) m ?_)
  intro x hx y hy
  exact masked_edge p (code S) m x y ((inside S x).mpr hx) (fun z => hy ((inside S y).mp z))

theorem indices_eq (p : Poset) (S : Finset (Fin p.code.N)) :
    indices f (p,code S) = code (pivots (target false p) S) := by
  rw [indices,← List.map_coe_finRange_eq_range,List.filter_map]
  conv_rhs => rw [code,Frontier.Exact.row,Frontier.listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,inside,prefixRank_eq h,pivots,mem_filter,mem_sdiff,mem_univ,true_and]

theorem extracts : Extracts (bases f) := by
  intro p A
  have sym := Cuts.reverse false p rfl
  obtain ⟨l,a⟩ := pivots_spec (target false p) A sym
  obtain ⟨r,b⟩ := pivots_spec (target false p) (univ \ A) sym
  rw [rank_complement _ sym A] at b
  have outside : takeOut (List.range p.code.N) (code A) = code (univ \ A) := by
    simpa only [full,univ_inter] using (project_code univ A).2
  exact ⟨_,_,⟨l,r⟩,max_le a b,by simp only [bases,outside,indices_eq h]; rfl⟩

end HasseJump.Clique.Search.Probe.Numeric
