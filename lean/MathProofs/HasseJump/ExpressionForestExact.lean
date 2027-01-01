import MathProofs.HasseJump.ExpressionForestProfiles
import MathProofs.HasseJump.ExpressionTwoCost

/-! # A polynomial test certifying a minimum palette

Use the existing two-colour decision to distinguish one, two and
three once a three-colour witness is available. Failure of the
certificate says nothing about the possibility of three colours.
-/

namespace HasseJump.Clique.Search.Woods
open HasseTreedepth Param
open Profiles (width target)
open Slots.Syntax (source)

variable (d : Bool) (p : Poset)

def ready := Two.test 4 0 p || (decide ((Two.discover 4 0 d p).1 ≤ 3) || eligible p)

def choose :=
  bif decide ((Two.discover 4 0 d p).1 ≤ 3) then Two.discover 4 0 d p
  else bif eligible p then forestTape p else Two.discover 4 0 d p

theorem choose_spec :
    ∃ k, ∃ t : Term (Fin p.code.N) (Fin k), t.Presents d (target d p) ∧ choose d p = source t := by
  rw [choose]
  cases decide ((Two.discover 4 0 d p).1 ≤ 3) with
  | true => exact Two.discover_spec 4 0 d p
  | false =>
    rw [Bool.cond_false]
    cases e : eligible p with
    | false => exact Two.discover_spec 4 0 d p
    | true =>
      obtain ⟨t,a,b,eq,_⟩ := forest_spec p e
      refine ⟨3,t,?_,eq⟩
      cases d
      · exact b
      · exact a

theorem palette (h : ready d p = true) : (choose d p).1 = width d p := by
  have cut := Two.truncated 4 0 d p le_rfl
  by_cases small : (Two.discover 4 0 d p).1 ≤ 3
  · rw [choose,decide_eq_true small,Bool.cond_true]
    obtain ⟨k,t,ht,e⟩ := Two.discover_spec 4 0 d p
    have le : width d p ≤ (Two.discover 4 0 d p).1 := by
      rw [e]
      exact ((Profiles.original_spec d p).2.1 k).mp ⟨t,ht⟩
    omega
  rw [choose,decide_eq_false small,Bool.cond_false]
  cases e : eligible p with
  | true =>
    obtain ⟨t,_,_,eq,_⟩ := forest_spec p e
    have le := three p d e
    rw [Bool.cond_true,eq]
    change 3 = width d p
    omega
  | false =>
    simp only [ready,decide_eq_false small,e,Bool.or_false] at h
    exact Two.exact_of_test 4 0 d p h

theorem minimum (h : ready d p = true) :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      choose d p = source t := by
  obtain ⟨k,t,ok,e⟩ := choose_spec d p
  have le := palette d p h
  rw [e] at le
  change k = width d p at le
  subst k
  exact ⟨t,ok,e⟩

theorem ready_of_forest (a : eligible p = true) : ready d p = true := by simp [ready,a]

theorem ready_of_band (a : Band.band p ≤ 1) : ready d p = true := by
  have le : (Two.discover 4 0 d p).1 ≤ 3 := by
    rw [Two.exact_of_band 4 0 d p le_rfl a]
    exact (Band.width_le p d).trans (Nat.add_le_add_right a 2)
  simp [ready,le]

variable {M : CostModel}

theorem pts_ready : PTS M (ready d) :=
  (Two.pts_test 4 0).or' ((PTS.le' (Two.pts_discover 4 0 d).fst' (PTS.const 3)).or' pts_eligible)

theorem pts_choose : PTS M (choose d) := by
  have base : PTS M (Two.discover 4 0 d) := Two.pts_discover 4 0 d
  exact PTS.cond' (PTS.le' base.fst' (PTS.const 3)) base (PTS.cond' pts_eligible pts_forestTape base)

end HasseJump.Clique.Search.Woods
