import MathProofs.HasseJump.ExpressionExteriorMinimum
import MathProofs.HasseJump.ExpressionCutTime

/-! # A polynomial test for the existence of a listed layout

Reuse the numerical split test. Every round filters the original
guide, so duplicates cannot multiply. Even a noncanonical mask used
as a splitter produces two canonical children of a canonical parent.
-/

namespace HasseJump.Clique.Search.Exterior.Screen
open HasseTreedepth Param Finset
open Cuts (load load_le)
open Cuts.Numeric (Masks code code_length count_eq update keep parts pairBit listed listed_iff)
open Profiles (target)

variable (d : Bool) (p : Poset) (D : Masks) (b : ℕ)

def rounds (j : ℕ) := (update d p p.code.N b D)^[j] []

def test := listed (rounds d p D b (p.code.N+1)) (List.range p.code.N)

private theorem step (j : ℕ) (S : Finset (Fin p.code.N)) :
    code S ∈ rounds d p D b (j+1) ↔ Listed D S ∧
      (S.card ≤ 1 ∨ ∃ A ∈ S.powerset, A.Nonempty ∧ (S \ A).Nonempty ∧
        code A ∈ rounds d p D b j ∧ code (S \ A) ∈ rounds d p D b j ∧
        load (target d p) A + load (target d p) (S \ A) ≤ b) := by
  have lim := (load_le (target d p) S).trans ((card_le_univ S).trans_eq (Fintype.card_fin _))
  have eq : rounds d p D b (j+1) = update d p p.code.N b D (rounds d p D b j) :=
    Function.iterate_succ_apply' _ _ _
  rw [eq,update,List.mem_filter,keep,Bool.and_eq_true,count_eq,decide_eq_true_eq,
    and_iff_right lim,Bool.or_eq_true,code_length,decide_eq_true_eq,List.any_eq_true,Listed]
  refine and_congr_right fun _ => or_congr Iff.rfl ?_
  constructor
  · rintro ⟨w,_,ok⟩
    obtain ⟨A,hA,l,r⟩ := parts S w
    refine ⟨A,hA,?_⟩
    simpa only [pairBit,l,r,Bool.and_eq_true,decide_eq_true_eq,listed_iff,
      code_length,card_pos,count_eq] using ok
  · rintro ⟨A,hA,ok⟩
    obtain ⟨l,r⟩ := Cuts.Numeric.select S (mem_powerset.mp hA)
    refine ⟨code A,ok.2.2.1,?_⟩
    simpa only [pairBit,l,r,Bool.and_eq_true,decide_eq_true_eq,listed_iff,
      code_length,card_pos,count_eq] using ok

variable {d p D b} {S : Finset (Fin p.code.N)} {j : ℕ}

theorem sound (h : code S ∈ rounds d p D b j) :
    Layout (target d p) (Listed D) b S := by
  induction j generalizing S with
  | zero => exact (List.not_mem_nil h).elim
  | succ j ih =>
    obtain ⟨root,small | ⟨A,sub,a,c,l,r,pair⟩⟩ := (step _ _ _ _ _ _).mp h
    · exact .base root small
    · have union := union_sdiff_of_subset (mem_powerset.mp sub)
      have sep : Disjoint A (S \ A) := disjoint_left.mpr fun _ m z => (mem_sdiff.mp z).2 m
      have tree := Layout.split (ih l) (ih r) (by rwa [union]) a c sep pair
      rwa [union] at tree

theorem stored (h : Layout (target d p) (Listed D) b S) (fuel : S.card < j) :
    code S ∈ rounds d p D b j := by
  induction h generalizing j with
  | @base S root small =>
    cases j with
    | zero => omega
    | succ j => exact (step _ _ _ _ _ _).mpr ⟨root,.inl small⟩
  | @split A B _ _ root a c sep pair il ir =>
    cases j with
    | zero => omega
    | succ j =>
      rw [card_union_of_disjoint sep] at fuel
      have ha := card_pos.mpr a
      have hc := card_pos.mpr c
      refine (step _ _ _ _ _ _).mpr ⟨root,.inr
        ⟨A,mem_powerset.mpr subset_union_left,a,?_⟩⟩
      rw [union_sdiff_cancel_left sep]
      exact ⟨c,il (by omega),ir (by omega),pair⟩

theorem test_iff : test d p D b = true ↔ Supports d p D b := by
  rw [test,listed_iff,← Cuts.Numeric.full]
  exact ⟨sound,fun h => stored h (by rw [card_univ,Fintype.card_fin]; omega)⟩

end HasseJump.Clique.Search.Exterior.Screen
