import MathProofs.DyadicRank.StoredBuildCross

/-! The diagonal vanishes even at arity zero. Stop only at the
prescribed depth, including on empty and singleton intervals. -/
noncomputable section
namespace DyadicRank.StoredBuild
open Finset
open Route (Input)
open StoredJet (Site)
variable {n p b q : ℕ} [Fact q.Prime]

set_option maxHeartbeats 1800000 in
theorem tree_eq (hq : q ≤ 2^b) (N : Input n) (v : Site n p → DualNumber (ZMod q))
    (zs : List (Row n (Site n p))) (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p))
    (hn : vs.Nodup) (hd : vs.length ≤ 2^d) (he : Outside N v vs.toFinset k C) :
    Block.eval v (tree q b N zs d vs k C) = rect (pairs N v zs) vs.toFinset vs.toFinset := by
  induction d generalizing vs k C with
  | zero =>
    have hs := vs.toFinset_card_le.trans (show vs.length ≤ 1 by simpa using hd)
    rw [tree,Block.eval,rect]
    symm
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
    simp [pairs,StoredJet.ends,card_le_one.mp hs x hx y hy]
  | succ d ih =>
    obtain ⟨hl,hr,hj⟩ := shores hn
    let s := (left vs).toFinset
    let t := (right vs).toFinset
    have hu : Accurate N v s t (factors (Site n p) q b N s t) :=
      fun _ hx _ hy => factors_eq hq N s t v hx hy
    have hw : Accurate N v t s (factors (Site n p) q b N t s) :=
      fun _ hx _ hy => factors_eq hq N t s v hx hy
    rw [pow_succ] at hd
    have hdl : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
    have hdr : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
    rw [Hier.partition vs] at he
    have her := he
    rw [union_comm] at her
    have h₁ := ih _ _ _ hl hdl (he.descend hj hu)
    have h₂ := ih _ _ _ hr hdr (her.descend hj.symm hw)
    rw [StoredCut.split_rect _ vs hn,tree,Block.eval,Block.eval,Block.eval,
      h₁,h₂,cross_eq zs he hj hu,cross_eq zs her hj.symm hw]

end DyadicRank.StoredBuild
