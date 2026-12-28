import MathProofs.HasseJump.BagBlocksRows
import MathProofs.HasseJump.BagTable

/-! # Keys local to one component, plus the empty-boundary suffixes -/

namespace HasseJump.Frontier.Exact.Blocks
open HasseTreedepth Param Finset BagTree

variable (P : Poset)

def members (i : ℕ) :=
  (List.range P.code.N).filter fun x => decide (label P x = i)

def remaining (i : ℕ) :=
  (List.range P.code.N).filter fun x => decide (i ≤ label P x)

def largest := maxList ((List.range P.code.N).map fun i => (members P i).length)

def keys : List (Pattern ℕ) :=
  ((List.range P.code.N).flatMap fun i => assignments (members P i)) ++
    ((List.range (P.code.N+1)).map fun i => (remaining P i,[]))

def table (k j : ℕ) : Bank := (nextBank P k (keys P))^[j] []

theorem members_eq (i : ℕ) : members P i = (row (group P i)).map Fin.val := by
  rw [members,← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp [Function.comp_def,mem_group]

theorem members_length (i : ℕ) : (members P i).length = (group P i).card := by
  rw [members_eq,List.length_map,row_length]

theorem le_largest (i : ℕ) : (members P i).length ≤ largest P := by
  by_cases h : i < P.code.N
  · exact le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)
  have zero : group P i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h (((mem_group P i x).mp hx) ▸ label_lt P x)
  rw [members_length,zero,card_empty]
  exact Nat.zero_le _

theorem largest_le_iff (b : ℕ) :
    largest P ≤ b ↔ ∀ i, (group P i).card ≤ b := by
  constructor
  · intro h i
    rw [← members_length]
    exact (le_largest P i).trans h
  · intro h
    apply maxList_le
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [members_length]
    exact h i

theorem suffix_key {i : ℕ} (hi : i ≤ P.code.N) :
    key (suffix P i) ∅ ∈ keys P := by
  have eq : remaining P i = (row (suffix P i)).map Fin.val := by
    rw [remaining,← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp [Function.comp_def,mem_suffix]
  have nil : row (∅ : Finset (Fin P.code.N)) = [] :=
    List.length_eq_zero_iff.mp (by rw [row_length,card_empty])
  exact List.mem_append.mpr (.inr (List.mem_map.mpr
    ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),by rw [key,eq,nil,List.map_nil]⟩))

private theorem restrict_row {n : ℕ} {S D : Finset (Fin n)} (h : S ⊆ D) :
    listing (row D) S = row S := by
  simp only [row,listing,List.filter_filter]
  refine List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_
  by_cases hx : x ∈ S
  · simp [hx,h hx]
  · simp [hx]

theorem local_key {i : ℕ} (hi : i < P.code.N) {S B : Finset (Fin P.code.N)}
    (d : Disjoint S B) (sub : S ∪ B ⊆ group P i) : key S B ∈ keys P := by
  refine List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩))
  let f : Fin P.code.N ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
  have eq : members P i = (row (group P i)).map f := members_eq P i
  have m := assignments_mem (row (group P i)) S B d
  rw [restrict_row (subset_union_left.trans sub),restrict_row (subset_union_right.trans sub)] at m
  rw [eq,Transport.assign]
  exact List.mem_map.mpr ⟨_,m,rfl⟩

end HasseJump.Frontier.Exact.Blocks
