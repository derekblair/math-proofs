import MathProofs.HasseJump.ExpressionReplace

/-! # Charging link and paint instructions to graph data -/

namespace HasseJump.Clique.Search
open Term Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K] {d : Bool}
  {l r t : Term V K} {i j : K}

def paletteOf (t : Term V K) := t.verts.image t.color

def pairsOf (d : Bool) (t : Term V K) :=
  (t.verts ×ˢ t.verts).filter fun p => t.edgeBit d p.1 p.2

theorem pair_iff {x y : V} : (x,y) ∈ pairsOf d t ↔
    (x ∈ t.verts ∧ y ∈ t.verts) ∧ t.edge d x y := by
  rw [pairsOf,mem_filter,mem_product,edgeBit_iff]

theorem fork_palette (l r : Term V K) :
    (paletteOf (fork l r)).card ≤ (paletteOf l).card + (paletteOf r).card := by
  refine (card_le_card ?_).trans (card_union_le (paletteOf l) (paletteOf r))
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  by_cases m : x ∈ l.verts
  · rw [color,if_pos m]
    exact mem_union_left _ (mem_image_of_mem l.color m)
  · rw [color,if_neg m]
    exact mem_union_right _ (mem_image_of_mem r.color ((mem_union.mp hx).resolve_left m))

theorem fork_pairs (d : Bool) (ok : (fork l r).Valid) :
    (pairsOf d (fork l r)).card = (pairsOf d l).card + (pairsOf d r).card := by
  have sep : Disjoint (pairsOf d l) (pairsOf d r) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ a b
    exact ok.2.2 x (pair_iff.mp a).1.1 (pair_iff.mp b).1.1
  have e : pairsOf d (fork l r) = pairsOf d l ∪ pairsOf d r := by
    ext ⟨x,y⟩
    simp only [mem_union,pair_iff,verts,edge]
    tauto
  rw [e,card_union_of_disjoint sep]

theorem Shortest.paint_lt (ok : t.Valid) (h : Shortest d (paint i j t)) :
    (paletteOf (paint i j t)).card < (paletteOf t).card := by
  obtain ⟨ne,⟨x,hx,xi⟩,⟨y,hy,yj⟩⟩ := h.merges ok
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    rw [color,recode]
    split
    · exact mem_image.mpr ⟨y,hy,yj⟩
    · exact mem_image_of_mem t.color hz
  · intro sub
    obtain ⟨z,_,e⟩ := mem_image.mp (sub (show i ∈ paletteOf t from mem_image.mpr ⟨x,hx,xi⟩))
    by_cases eq : t.color z = i
    · exact ne (by simpa [color,recode,eq] using e.symm)
    · exact eq (by simpa [color,recode,eq] using e)

theorem Shortest.link_lt (ok : t.Valid) (h : Shortest d (link i j t)) :
    (pairsOf d t).card < (pairsOf d (link i j t)).card := by
  apply card_lt_card
  constructor
  · rintro ⟨x,y⟩ m
    obtain ⟨p,e⟩ := pair_iff.mp m
    exact pair_iff.mpr ⟨p,Or.inl e⟩
  · intro sub
    have c : Copy d (link i j t) t := by
      refine ⟨⟨rfl,fun _ _ => rfl⟩,ok,?_⟩
      intro x hx y hy
      exact ⟨Or.inl,fun e => (pair_iff.mp (sub (pair_iff.mpr ⟨⟨hx,hy⟩,e⟩))).2⟩
    have len := h t c
    rw [nodes] at len
    omega

end HasseJump.Clique.Search
