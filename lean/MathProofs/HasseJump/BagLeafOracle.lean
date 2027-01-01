import MathProofs.HasseJump.BagLeafDirectory
import MathProofs.HasseJump.BagLeafExpose
import MathProofs.HasseJump.BagLeafPieces

/-! # Unrestricted queries from a bounded bag directory

The layer index pays for names still to be exposed. When a component
is nonempty, its first intersecting bag removes at least one name.
The other components at the current root do not consume this budget.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k j : ℕ} {G : Fin n → Fin n → Bool} {U A B D C F : Area n} {R : Rows n}

theorem join_piece (sym : ∀ x y, G x y = G y x) (sub : B ⊆ U) (cap : B.card ≤ k+1)
    (inside : D ⊆ B ∪ C) (ok : allows G U B (D,D ∪ C) = true)
    (m : (D,D ∪ C) ∈ hidden G U k) : (B,B ∪ C) ∈ hidden G U k := by
  obtain ⟨g,sm,v,eq⟩ := (mem_hidden sym).mp m
  rw [eq] at ok
  have tip : allows G U B (row (.tip B)) = true := by
    simp [allows,row,GuideTree.names,GuideTree.bag]
  refine (mem_hidden sym).mpr ⟨.fork B (.tip B) g,small_fork.mpr ⟨cap,small_tip.mpr cap,sm⟩,
    (valid_fork sym).mpr ⟨sub,Valid.tip sub,v,tip,ok,inter_subset_left⟩,Prod.ext rfl ?_⟩
  change B ∪ C = B ∪ (B ∪ g.names)
  rw [← (Prod.mk.inj eq).2]
  ext x
  have inc : x ∈ D → x ∈ B ∪ C := fun h => inside h
  simp only [mem_union] at inc ⊢
  tauto

def Sound (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (R : Rows n) :=
  ∀ B C, (B,C) ∈ R → (B,B ∪ C) ∈ hidden G U k

theorem Sound.query_mem (sym : ∀ x y, G x y = G y x) (h : Sound G U k R)
    (t : query G U k R B F = true) : (B,F) ∈ hidden G U k := by
  obtain ⟨a,b,c,d⟩ := query_iff.mp t
  refine (pieces_iff sym).mpr ⟨a,b,c,?_⟩
  intro W m hit
  obtain ⟨sub,row⟩ := d W m hit
  exact ⟨sub,h B W row⟩

theorem layer_sound (sym : ∀ x y, G x y = G y x) (j : ℕ) :
    Sound G U k (layer G U k j) := by
  induction j with
  | zero => exact fun _ _ m => (notMem_empty _ m).elim
  | succ j ih =>
    intro P W m
    obtain ⟨key,D,_,sub,_,ok,q⟩ := mem_layer.mp m
    obtain ⟨⟨a,b⟩,_⟩ := mem_directory.mp key
    exact join_piece sym a b sub ok (ih.query_mem sym q)

theorem exposed_drop (hit : (D ∩ C).Nonempty) : ((D ∪ C) \ D).card < C.card := by
  refine card_lt_card ⟨?_,?_⟩
  · intro x m
    obtain ⟨a,b⟩ := mem_sdiff.mp m
    exact (mem_union.mp a).resolve_left b
  intro sub
  obtain ⟨x,hx⟩ := hit
  obtain ⟨a,b⟩ := mem_inter.mp hx
  exact (mem_sdiff.mp (sub b)).2 a

theorem query_complete (sym : ∀ x y, G x y = G y x) (m : (B,F) ∈ hidden G U k)
    (size : (F \ B).card ≤ j) : query G U k (layer G U k j) B F = true := by
  induction j generalizing B F with
  | zero =>
    obtain ⟨a,b,c,_⟩ := (pieces_iff sym).mp m
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero size))
    refine query_iff.mpr ⟨a,b,c,?_⟩
    intro W comp hit
    obtain ⟨x,hx⟩ := hit
    obtain ⟨v,_,rfl⟩ := residual_mem comp
    exact ((mem_sdiff.mp (sideOf_subset _ _ _ (mem_inter.mp hx).1)).2
      (sub (mem_inter.mp hx).2)).elim
  | succ j ih =>
    obtain ⟨a,b,c,pieces⟩ := (pieces_iff sym).mp m
    refine query_iff.mpr ⟨a,b,c,?_⟩
    intro W comp hit
    obtain ⟨sub,piece⟩ := pieces W comp hit
    have small : W.card ≤ j+1 := by
      refine (card_le_card (show W ⊆ F \ B from ?_)).trans size
      obtain ⟨v,_,rfl⟩ := residual_mem comp
      exact fun _ hx => mem_sdiff.mpr ⟨sub hx,(mem_sdiff.mp (sideOf_subset _ _ _ hx)).2⟩
    obtain ⟨D,inside,cap,meet,ok,child⟩ := expose sym comp piece
    have next := Nat.le_of_lt_succ ((exposed_drop meet).trans_le small)
    exact ⟨sub,mem_layer.mpr ⟨mem_directory.mpr ⟨⟨a.trans b,c⟩,comp⟩,D,
      mem_smallBags.mpr ⟨inside.trans ((union_subset a sub).trans b),cap⟩,
      inside,meet,ok,ih child next⟩⟩

def oracle (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) : Query n :=
  query G U k (layer G U k U.card)

theorem oracle_correct (sym : ∀ x y, G x y = G y x) : Correct G U k (oracle G U k) := by
  intro B F
  refine ⟨(layer_sound sym U.card).query_mem sym,fun m => query_complete sym m ?_⟩
  exact card_le_card (sdiff_subset.trans ((pieces_iff sym).mp m).2.1)

def directional (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (s : Target n) :=
  solve G U A k (oracle G U k) s

theorem directional_eq (sym : ∀ x y, G x y = G y x) (s : Target n) :
    directional G U A k s = roots G U A k s :=
  solve_eq sym (oracle_correct sym) s

end HasseJump.Frontier.Detour.Leaf.Direction
