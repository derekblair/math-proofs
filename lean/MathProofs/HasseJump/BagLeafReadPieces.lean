import MathProofs.HasseJump.BagLeafStitch

/-! # Reading unrestricted rows from a bounded directory

At every layer the keys are exactly the decision keys. The associated
function is called only on a positive key, after the forward test.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k j : ℕ} {G : Fin n → Fin n → Bool} {U B C F : Area n}
  {T : Book n (GuideTree n)} {R : Rows n}

def selected (G : Fin n → Fin n → Bool) (U B F : Area n) :=
  (parts (induced G U) U B).filter fun C => decide (C ∩ F).Nonempty

theorem mem_selected :
    C ∈ selected G U B F ↔ C ∈ Guide.residual (induced G U) U B ∧ (C ∩ F).Nonempty := by
  rw [selected,List.mem_filter,← List.mem_toFinset,parts_eq,decide_eq_true_eq]

theorem selected_span (pass : query G U k R B F = true) :
    spanParts (selected G U B F) = F \ B := by
  obtain ⟨_,sub,_,ok⟩ := query_iff.mp pass
  ext x
  simp only [spanParts,mem_biUnion,List.mem_toFinset,mem_selected]
  constructor
  · rintro ⟨W,⟨m,hit⟩,hx⟩
    refine mem_sdiff.mpr ⟨(ok W m hit).1 hx,?_⟩
    obtain ⟨v,_,rfl⟩ := residual_mem m
    exact (mem_sdiff.mp (sideOf_subset _ _ _ hx)).2
  intro hx
  obtain ⟨f,b⟩ := mem_sdiff.mp hx
  have a : x ∈ sideOf (induced G U) univ B x := mem_sideOf_self b
  exact ⟨_,⟨mem_residual (mem_sdiff.mpr ⟨sub f,b⟩),x,mem_inter.mpr ⟨a,f⟩⟩,a⟩

def assembleRow (G : Fin n → Fin n → Bool) (U : Area n) (T : Book n (GuideTree n))
    (B F : Area n) := stitch T.read B (selected G U B F)

theorem assembleRow_spec (sym : ∀ x y, G x y = G y x)
    (h : T.Records R (Piece G U k)) (pass : query G U k R B F = true) :
    Branch G U k (B,F) (assembleRow G U T B F) ∧
      forks (assembleRow G U T B F) ≤ (F \ B).card := by
  obtain ⟨a,b,c,d⟩ := query_iff.mp pass
  have nd : (selected G U B F).Nodup := (parts_nodup _ _ _).filter _
  have ans := stitch_spec (r := T.read) sym (a.trans b) c nd (by
    intro W m
    obtain ⟨p,q⟩ := mem_selected.mp m
    exact ⟨p,h.2 _ (d W p q).2⟩)
  rw [selected_span pass,union_sdiff_of_subset a] at ans
  exact ans

def children (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (R : Rows n)
    (B C : Area n) : Rows n :=
  ((smallBags U k).filter fun D => D ⊆ B ∪ C ∧ (D ∩ C).Nonempty ∧
    allows G U B (D,D ∪ C) = true ∧ query G U k R D (D ∪ C) = true).image fun D => (D,D ∪ C)

def readLayer (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) : ℕ → Book n (GuideTree n)
  | 0 => ⟨∅,fun v => .tip v.1⟩
  | j+1 =>
    let T := readLayer G U k j
    ⟨(directory G U k).filter fun v => (children G U k T.keys v.1 v.2).Nonempty,
      fun v =>
        let w := firstRow (children G U k T.keys v.1 v.2)
        assembleRow G U T w.1 w.2⟩

theorem readLayer_spec (sym : ∀ x y, G x y = G y x) (j : ℕ) :
    (readLayer G U k j).Records (layer G U k j) (Piece G U k) := by
  induction j with
  | zero => exact ⟨rfl,fun _ m => (notMem_empty _ m).elim⟩
  | succ j ih =>
    constructor
    · ext ⟨W,V⟩
      simp only [readLayer,ih.1,mem_filter,mem_layer,children,image_nonempty,filter_nonempty_iff]
    rintro ⟨W,V⟩ m
    obtain ⟨_,D,a,b,c,d,e⟩ := mem_layer.mp m
    have hit : (children G U k (layer G U k j) W V).Nonempty :=
      ⟨_,mem_image.mpr ⟨D,mem_filter.mpr ⟨a,b,c,d,e⟩,rfl⟩⟩
    simp only [readLayer,ih.1]
    obtain ⟨Q,h,eq⟩ := mem_image.mp (firstRow_mem hit)
    obtain ⟨_,inside,meet,allow,pass⟩ := mem_filter.mp h
    unfold children
    rw [← eq]
    obtain ⟨⟨sm,v,rowEq⟩,cost⟩ := assembleRow_spec sym ih pass
    refine ⟨sm,v,rowEq ▸ allow,?_,cost.trans_lt (exposed_drop meet)⟩
    change W ∪ (assembleRow G U (readLayer G U k j) Q (Q ∪ V)).names = W ∪ V
    rw [← (Prod.mk.inj rowEq).2]
    exact Subset.antisymm (union_subset subset_union_left (union_subset inside subset_union_right))
      (union_subset subset_union_left (subset_union_right.trans subset_union_right))

end HasseJump.Frontier.Detour.Leaf.Direction
