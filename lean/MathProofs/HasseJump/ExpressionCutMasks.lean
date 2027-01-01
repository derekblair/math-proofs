import MathProofs.HasseJump.ExpressionCutRows
import MathProofs.HasseJump.BagMinimumCost

/-! # Canonical supports and binary splits in the list implementation

Projection of ternary assignments is allowed to repeat a support.
The next round always filters this fixed list, so repetitions do not
multiply across rounds.
-/

namespace HasseJump.Clique.Search.Cuts.Numeric
open HasseTreedepth Param Finset Frontier

abbrev Masks := List (List ℕ)

def bank (n : ℕ) : Masks := (assignments (List.range n)).map Prod.fst

def takeIn (s w : List ℕ) := s.filter fun i => decide (i ∈ w)
def takeOut (s w : List ℕ) := s.filter fun i => !decide (i ∈ w)

variable {n : ℕ} (S : Finset (Fin n))

theorem code_length : (code S).length = S.card := by
  rw [code,List.length_map,Exact.row_length]

theorem full (n : ℕ) : code (univ : Finset (Fin n)) = List.range n := by
  simp [code,Exact.row,listing,List.map_coe_finRange_eq_range]

theorem stored : code S ∈ bank n :=
  List.mem_map.mpr ⟨_,Exact.key_mem (S := S) (B := ∅) (by simp),rfl⟩

theorem parts (w : List ℕ) :
    ∃ A ∈ S.powerset, takeIn (code S) w = code A ∧ takeOut (code S) w = code (S \ A) := by
  refine ⟨S.filter fun x => x.val ∈ w,mem_powerset.mpr (filter_subset _ _),?_,?_⟩
  · simp only [takeIn,code,Exact.row,listing,List.filter_map,List.filter_filter]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,Bool.and_eq_true,decide_eq_true_eq,mem_filter,and_comm]
  · simp only [takeOut,code,Exact.row,listing,List.filter_map,List.filter_filter]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
      decide_eq_true_eq,mem_filter,mem_sdiff]
    tauto

theorem select {A : Finset (Fin n)} (sub : A ⊆ S) :
    takeIn (code S) (code A) = code A ∧ takeOut (code S) (code A) = code (S \ A) := by
  obtain ⟨B,_,l,r⟩ := parts S (code A)
  have eq : B = A := by
    ext x
    rw [← inside B x,← l,takeIn,List.mem_filter,decide_eq_true_eq,inside,inside]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  subst B
  exact ⟨l,r⟩

end HasseJump.Clique.Search.Cuts.Numeric
