import MathProofs.HasseJump.BagAtomSize

/-! # Independent alphabets for successive boundaries

The two boundaries can straddle a cut. The machine runs the panel
on one concatenated list, so each may use its own three names.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Finset BagTree
open Slices (names names_mem rows tag entries)
open District (words words_mem panel)

variable (P : Poset) (L : ℕ)

def options : List (List ℕ) :=
  (rows P.code.N 3).flatMap fun s => (List.range (P.code.N+1)).flatMap fun a =>
    words (a :: members P L s) (L+1)

def keys := panel P (options P L)

def table (k j : ℕ) : Bank := (nextBank P k (keys P L))^[j] []

variable [DecidableRel (HasseAdj P.code.rel)] (r : Fin P.code.N → Fin P.code.N → Bool)

structure Frame (k : ℕ) (S B : Finset (Fin P.code.N)) : Prop where
  here : Local P r B
  small : B.card ≤ k+1
  sep : Disjoint S B
  boundary : ∀ x ∈ S, ∀ y, y ∉ S → HasseAdj P.code.rel x y → y ∈ B
  index : ∃ H, Local P r H ∧ H.card ≤ L+1 ∧ ∃ i ≤ P.code.N, ∃ j ≤ P.code.N,
    ∀ x, x ∈ S ↔ ((x ∉ B ∧ x ∉ H) ∧ (i = P.code.N ∨ tag P H x = i)) ∧ j ≤ tag P B x

theorem root (k : ℕ) : Frame P L r k univ ∅ := by
  have loc : Local P r ∅ := ⟨by simp [Together],.inl rfl⟩
  exact ⟨loc,by simp,by simp,by simp,∅,loc,by simp,P.code.N,le_rfl,0,Nat.zero_le _,by simp⟩

variable {P L r} {k : ℕ} {S B : Finset (Fin P.code.N)}

theorem option_mem (loc : Local P r B) (size : B.card ≤ L+1)
    (bottom : ∀ x y, r x y → Pairs.Leaf P L y → x = y) : names P B ∈ options P L := by
  obtain ⟨s,ms,a,ha,sub⟩ := loc.alphabet bottom
  refine List.mem_flatMap.mpr ⟨s,ms,List.mem_flatMap.mpr
    ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le ha),words_mem _ _ _ ?_ ?_⟩⟩
  · rw [names,List.length_map,row_length]
    exact size
  intro i hi
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  rw [← List.mem_toFinset,row_set] at hv
  rw [List.mem_cons,members_eq,names_mem]
  exact sub v hv

theorem frame_key (f : Frame P L r k S B) (le : k ≤ L)
    (bottom : ∀ x y, r x y → Pairs.Leaf P L y → x = y) : key S B ∈ keys P L := by
  obtain ⟨H,loc,cap,i,hi,j,hj,eq⟩ := f.index
  have cur := option_mem f.here (f.small.trans (Nat.succ_le_succ le)) bottom
  have old := option_mem loc cap bottom
  refine List.mem_flatMap.mpr ⟨names P B,cur,List.mem_flatMap.mpr
    ⟨names P H,old,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),
      List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩⟩⟩⟩
  have e : (List.range P.code.N).filter (Slices.select P (names P B) (names P H) i j) =
      (row S).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range,List.filter_map,row,listing]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    simp only [Function.comp_def,Slices.select,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,decide_eq_true_eq,names_mem,eq,tag]
  rw [entries,e] <;> rfl

end HasseJump.Frontier.Exact.Atoms
