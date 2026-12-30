import MathProofs.HasseJump.BagSlicesAdaptive

/-! # Boundary words from one Hasse component

Use local indices during enumeration and original vertex numbers during
checking. The extra empty alphabet at index n supplies the empty pair of
words even on the empty order. Both component thresholds remain global.
-/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param Finset BagTree
open Slices (names names_mem tag rows rows_mem entries)

def words (xs : List ℕ) (k : ℕ) :=
  (rows xs.length k).map fun w => w.map fun j => xs.getD j 0

theorem words_mem (xs ys : List ℕ) (k : ℕ)
    (size : ys.length ≤ k) (sub : ∀ y ∈ ys, y ∈ xs) : ys ∈ words xs k := by
  refine List.mem_map.mpr ⟨ys.map (fun y => xs.idxOf y),rows_mem _ _ _ ?_ ?_,?_⟩
  · rw [List.length_map]
    exact size
  · intro j hj
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    exact List.idxOf_lt_length_iff.mpr (sub y hy)
  · rw [List.map_map]
    calc
      _ = ys.map id := by
        refine List.map_congr_left fun y hy => ?_
        have lt := List.idxOf_lt_length_iff.mpr (sub y hy)
        change xs.getD (xs.idxOf y) 0 = y
        rw [List.getD_eq_getElem _ _ lt,List.getElem_idxOf lt]
      _ = ys := List.map_id ys

variable (P : Poset) (K : ℕ)

def panel (bs : List (List ℕ)) : List (Pattern ℕ) :=
  let ids := List.range (P.code.N+1)
  bs.flatMap fun b => bs.flatMap fun h => ids.flatMap fun i =>
    ids.map fun j => entries P b h i j

def keys : List (Pattern ℕ) :=
  (List.range (P.code.N+1)).flatMap fun g =>
    panel P (words (Blocks.members P g) (K+1))

def table (k j : ℕ) : Bank := (nextBank P k (keys P K))^[j] []

/-- Both boundaries lie in one group. When the current boundary is empty
the remaining vertices may still span several groups. -/
def Located (S B : Finset (Fin P.code.N)) : Prop :=
  ∃ g ≤ P.code.N, B ⊆ Blocks.group P g ∧ (B = ∅ ∨ S ⊆ Blocks.group P g) ∧
    ∃ H : Finset (Fin P.code.N), H ⊆ Blocks.group P g ∧ H.card ≤ K+1 ∧
      ∃ i ≤ P.code.N, ∃ j ≤ P.code.N,
        ∀ x, x ∈ S ↔ ((x ∉ B ∧ x ∉ H) ∧ (i = P.code.N ∨ tag P H x = i)) ∧ j ≤ tag P B x

theorem located_univ : Located P K univ ∅ :=
  ⟨P.code.N,le_rfl,empty_subset _,.inl rfl,∅,empty_subset _,by simp,
    P.code.N,le_rfl,0,Nat.zero_le _,by simp⟩

theorem located_key (S B : Finset (Fin P.code.N))
    (h : Located P K S B) (size : B.card ≤ K+1) : key S B ∈ keys P K := by
  obtain ⟨g,hg,bg,_,H,sub,cap,i,hi,j,hj,eq⟩ := h
  have row_mem (A : Finset (Fin P.code.N)) (a : A.card ≤ K+1) (ag : A ⊆ Blocks.group P g) :
      names P A ∈ words (Blocks.members P g) (K+1) := by
    refine words_mem _ _ _ (by rw [names,List.length_map,row_length]; exact a) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [Blocks.members_eq]
    rw [← List.mem_toFinset,row_set] at hy
    exact (names_mem P (Blocks.group P g) y).mpr (ag hy)
  refine List.mem_flatMap.mpr ⟨g,List.mem_range.mpr (Nat.lt_succ_of_le hg),
    List.mem_flatMap.mpr ⟨names P B,row_mem B size bg,List.mem_flatMap.mpr
      ⟨names P H,row_mem H cap sub,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),
        List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩⟩⟩⟩⟩
  have e : (List.range P.code.N).filter (Slices.select P (names P B) (names P H) i j) =
      (row S).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,Slices.select,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,decide_eq_true_eq,names_mem,eq,tag]
  rw [entries,e] <;> rfl

end HasseJump.Frontier.Exact.District
