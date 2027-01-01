import MathProofs.HasseJump.ExpressionExteriorGuide

/-! # A quadratic horizon under an arbitrary guide

Replacing a term by a globally shortest copy might introduce supports
outside the guide. Instead prune inside the original tree. An empty
child can be discarded with its fork. Keep a link only if it adds a
pair, and a paint only if it merges occupied colours.
-/

namespace HasseJump.Clique.Search.Exterior
open Term Finset

variable {V K : Type} [DecidableEq V] [DecidableEq K]
  {D : Finset V → Prop} {d : Bool} {t u : Term V K}

private theorem prune_link (h : Pruned D d t u) {i j : K} (ne : i ≠ j) :
    ∃ v, Pruned D d (link i j t) v := by
  have step := h.charge
  have e : paletteOf (link i j t) = paletteOf t := rfl
  have inc : pairsOf d t ⊆ pairsOf d (link i j t) := by
    rintro ⟨x,y⟩ m
    obtain ⟨p,a⟩ := pair_iff.mp m
    exact pair_iff.mpr ⟨p,Or.inl a⟩
  by_cases sub : pairsOf d (link i j t) ⊆ pairsOf d t
  · refine ⟨u,⟨⟨h.copy.support,h.copy.colors⟩,h.copy.valid,?_⟩,h.guide,
      Nat.le_succ_of_le h.size,?_⟩
    · intro x hx y hy
      refine (h.copy.arcs x hx y hy).trans ⟨Or.inl,fun a => ?_⟩
      exact (pair_iff.mp (sub (pair_iff.mpr ⟨⟨hx,hy⟩,a⟩))).2
    · rw [e,verts,Subset.antisymm sub inc]
      exact step
  have more : (pairsOf d t).card < (pairsOf d (link i j t)).card :=
    card_lt_card ⟨inc,sub⟩
  refine ⟨_,h.copy.link ne,h.guide,Nat.succ_le_succ h.size,?_⟩
  rw [nodes,e,verts]
  omega

private theorem prune (d : Bool) (ok : t.Valid) (g : Guided D t)
    (live : t.verts.Nonempty) : ∃ u, Pruned D d t u := by
  induction t with
  | empty i => simp [verts] at live
  | leaf x i =>
    refine ⟨_,Copy.refl ok,g,le_rfl,?_⟩
    have one : (paletteOf (Term.leaf x i)).card = 1 := by simp [paletteOf,verts]
    rw [one,nodes,verts,card_singleton]
    omega
  | paint i j t ih =>
    obtain ⟨u,h⟩ := ih ok g live
    exact h.paint i j
  | link i j t ih =>
    obtain ⟨u,h⟩ := ih ok.1 g live
    exact prune_link h ok.2
  | fork l r il ir =>
    have sep : Disjoint l.verts r.verts := disjoint_left.mpr fun x hx => ok.2.2 x hx
    have pal := fork_palette l r
    rcases l.verts.eq_empty_or_nonempty with le | left
    · have right : r.verts.Nonempty := by simpa only [verts,le,empty_union] using live
      obtain ⟨v,h⟩ := ir ok.2.1 g.2.2 right
      have step := h.charge
      have len := h.size
      refine ⟨v,⟨⟨by simp [verts,le,h.copy.support],?_⟩,h.copy.valid,?_⟩,h.guide,?_,?_⟩
      · intro x hx
        simp only [verts,le,empty_union] at hx
        simp [color,le,h.copy.colors x hx]
      · intro x hx y hy
        simp only [verts,le,empty_union] at hx hy
        simp [edge,le,hx,hy,h.copy.arcs x hx y hy]
      · rw [nodes]; omega
      · have zero : (paletteOf l).card = 0 := by simp [paletteOf,le]
        rw [fork_pairs d ok,verts,le,empty_union]
        omega
    obtain ⟨u,a⟩ := il ok.1 g.2.1 left
    have sl := a.charge
    have ul := a.size
    rcases r.verts.eq_empty_or_nonempty with re | right
    · refine ⟨u,⟨⟨by simp [verts,re,a.copy.support],?_⟩,a.copy.valid,?_⟩,a.guide,?_,?_⟩
      · intro x hx
        simp only [verts,re,union_empty] at hx
        simp [color,hx,a.copy.colors x hx]
      · intro x hx y hy
        simp only [verts,re,union_empty] at hx hy
        simp [edge,re,hx,hy,a.copy.arcs x hx y hy]
      · rw [nodes]; omega
      · have zero : (paletteOf r).card = 0 := by simp [paletteOf,re]
        rw [fork_pairs d ok,verts,re,union_empty]
        omega
    obtain ⟨v,b⟩ := ir ok.2.1 g.2.2 right
    have sr := b.charge
    refine ⟨_,a.copy.fork b.copy ok.2.2,⟨?_,a.guide,b.guide⟩,
      Nat.succ_le_succ (Nat.add_le_add ul b.size),?_⟩
    · rw [a.copy.support,b.copy.support]
      exact g.1
    · rw [nodes,verts,card_union_of_disjoint sep,fork_pairs d ok]
      omega

omit [DecidableEq V] [DecidableEq K] in
private theorem colour (t : Term V K) : ∃ _i : K, 1 ≤ t.nodes := by
  induction t with
  | empty i => exact ⟨i,le_rfl⟩
  | leaf _ i => exact ⟨i,le_rfl⟩
  | fork _ _ il _ => exact ⟨il.choose,Nat.succ_pos _⟩
  | paint i _ _ _ | link i _ _ _ => exact ⟨i,Nat.succ_pos _⟩

theorem compress (d : Bool) (ok : t.Valid) (g : Guided D t)
    {n : ℕ} (size : t.verts.card ≤ n) :
    ∃ u, Copy d t u ∧ Guided D u ∧ u.nodes ≤ t.nodes ∧ u.nodes ≤ horizon n := by
  rcases t.verts.eq_empty_or_nonempty with e | live
  · obtain ⟨i,len⟩ := colour t
    have root := g.root
    rw [e] at root
    exact ⟨.empty i,⟨⟨e.symm,by simp [e]⟩,trivial,by simp [e]⟩,root,len,Nat.succ_pos _⟩
  obtain ⟨u,h⟩ := prune d ok g live
  have p : (pairsOf d t).card ≤ n*n := by
    unfold pairsOf
    refine (card_filter_le _ _).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul size size
  refine ⟨u,h.copy,h.guide,h.size,?_⟩
  have step := h.charge
  unfold horizon
  omega

end HasseJump.Clique.Search.Exterior
