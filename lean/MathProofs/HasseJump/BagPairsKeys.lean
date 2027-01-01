import MathProofs.HasseJump.BagPairsForest

/-! # Two boundary words with one extra letter

Loop over a component index and one global name. Only the current
boundary may need that extra name, when entering a terminal leaf.
The earlier boundary consists entirely of retained vertices.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Finset BagTree
open Slices (names names_mem tag entries)
open District (words words_mem panel)

variable (P : Poset) (L : ℕ)

def keys : List (Pattern ℕ) :=
  (List.range (P.code.N+1)).flatMap fun g => (List.range (P.code.N+1)).flatMap fun a =>
    panel P (words (a :: members P L g) (L+1))

def table (k j : ℕ) : Bank := (nextBank P k (keys P L))^[j] []

def Located (S B : Finset (Fin P.code.N)) : Prop :=
  ∃ g ≤ P.code.N, B ⊆ Blocks.group P g ∧ (B = ∅ ∨ S ⊆ Blocks.group P g) ∧
    (∃ a ≤ P.code.N, ∀ x ∈ B, x.val = a ∨ ¬ Leaf P L x) ∧
    ∃ H : Finset (Fin P.code.N), H ⊆ core P L g ∧ H.card ≤ L+1 ∧
      ∃ i ≤ P.code.N, ∃ j ≤ P.code.N,
        ∀ x, x ∈ S ↔ ((x ∉ B ∧ x ∉ H) ∧ (i = P.code.N ∨ tag P H x = i)) ∧ j ≤ tag P B x

theorem located_univ : Located P L univ ∅ :=
  ⟨P.code.N,le_rfl,empty_subset _,.inl rfl,⟨0,Nat.zero_le _,by simp⟩,
    ∅,empty_subset _,by simp,P.code.N,le_rfl,0,Nat.zero_le _,by simp⟩

theorem located_key (S B : Finset (Fin P.code.N))
    (h : Located P L S B) (size : B.card ≤ L+1) : key S B ∈ keys P L := by
  obtain ⟨g,hg,bg,_,⟨a,ha,aux⟩,H,sub,cap,i,hi,j,hj,eq⟩ := h
  have row_mem (A : Finset (Fin P.code.N)) (s : A.card ≤ L+1)
      (incl : ∀ x ∈ A, x.val = a ∨ x ∈ core P L g) :
      names P A ∈ words (a :: members P L g) (L+1) := by
    refine words_mem _ _ _ (by rw [names,List.length_map,row_length]; exact s) ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [← List.mem_toFinset,row_set] at hy
    rw [List.mem_cons,members_eq]
    exact (incl y hy).imp_right (names_mem P (core P L g) y).mpr
  have cur := row_mem B size fun x m =>
    (aux x m).imp_right fun nx => (mem_core P L g x).mpr ⟨bg m,nx⟩
  have old := row_mem H cap fun _ m => .inr (sub m)
  refine List.mem_flatMap.mpr ⟨g,List.mem_range.mpr (Nat.lt_succ_of_le hg),
    List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le ha),List.mem_flatMap.mpr
      ⟨names P B,cur,List.mem_flatMap.mpr ⟨names P H,old,List.mem_flatMap.mpr
        ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),List.mem_map.mpr
          ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩⟩⟩⟩⟩⟩
  have e : (List.range P.code.N).filter (Slices.select P (names P B) (names P H) i j) =
      (row S).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,Slices.select,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,decide_eq_true_eq,names_mem,eq,tag]
  rw [entries,e] <;> rfl

end HasseJump.Frontier.Exact.Pairs
