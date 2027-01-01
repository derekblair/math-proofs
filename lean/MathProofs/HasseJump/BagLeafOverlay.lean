import MathProofs.HasseJump.BagLeafStretch

/-! # Combining matched forks and restoring hidden branches

For each input bag some output bag contains it. This lets the graph
edge check wait until after the entire construction. Cross terms in
the linkedness tests reduce to the first input at a shared name.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port
open Finset Guide

variable {n k i j d e : ℕ} {U V A B C D : Area n}
  {l r x y g h z w : GuideTree n} {s t : Target n}

structure Joined (k d : ℕ) (g h z : GuideTree n) : Prop where
  root : z.bag = g.bag ∪ h.bag
  names : z.names = g.names ∪ h.names
  linked : z.Linked
  small : Small k z
  first : Keeps g z
  second : Keeps h z
  count : forks z + d = forks g + forks h

theorem Joined.swap (p : Joined k d g h z) : Joined k d h g z := by
  exact ⟨p.root.trans (union_comm _ _),p.names.trans (union_comm _ _),p.linked,p.small,
    p.second,p.first,p.count.trans (Nat.add_comm _ _)⟩

theorem joint_cap (a : B ∈ choices U A k C i) (b : D ∈ choices V A k C j)
    (cap : C.card + i + j ≤ k+1) : (B ∪ D).card ≤ k+1 := by
  obtain ⟨_,m,l,_⟩ := mem_filter.mp a
  obtain ⟨_,q,r,_⟩ := mem_filter.mp b
  have cover : B ∪ D ⊆ C ∪ ((B \ A) ∪ (D \ A)) := by
    intro u hu
    by_cases hit : u ∈ A
    · rcases mem_union.mp hu with f | f
      · exact mem_union_left _ (m ▸ mem_inter.mpr ⟨f,hit⟩)
      exact mem_union_left _ (q ▸ mem_inter.mpr ⟨f,hit⟩)
    exact mem_union_right _ ((mem_union.mp hu).elim
      (fun f => mem_union_left _ (mem_sdiff.mpr ⟨f,hit⟩))
      (fun f => mem_union_right _ (mem_sdiff.mpr ⟨f,hit⟩)))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add l r)) _).trans
      (by omega)))

theorem boundary_eq (m : Mate k s t) (p : Fixed U A k s g) (q : Fixed V A k t h) :
    g.names ∩ A = h.names ∩ A := by
  obtain ⟨_,a,b⟩ := fixed_iff.mp p
  obtain ⟨_,c,f⟩ := fixed_iff.mp q
  rw [b.boundary,f.boundary,a.regions.2,c.regions.2,m.same.2.1]

theorem joint_link {L R X Y E F : Area n}
    (share : (L ∪ R) ∩ (X ∪ Y) ⊆ A)
    (same : R ∩ A = Y ∩ A) (p : L ∩ R ⊆ E) (q : X ∩ Y ⊆ F)
    (other : L ∩ A = X ∩ A) : (L ∪ X) ∩ (R ∪ Y) ⊆ E ∪ F := by
  intro u hu
  obtain ⟨a,b⟩ := mem_inter.mp hu
  rcases mem_union.mp a with i | i <;> rcases mem_union.mp b with j | j
  · exact mem_union_left _ (p (mem_inter.mpr ⟨i,j⟩))
  · have h := share (mem_inter.mpr ⟨mem_union_left _ i,mem_union_right _ j⟩)
    have hit : u ∈ R ∩ A := same.symm ▸ mem_inter.mpr ⟨j,h⟩
    exact mem_union_left _ (p (mem_inter.mpr ⟨i,(mem_inter.mp hit).1⟩))
  · have h := share (mem_inter.mpr ⟨mem_union_right _ j,mem_union_left _ i⟩)
    have hit : u ∈ L ∩ A := other.symm ▸ mem_inter.mpr ⟨i,h⟩
    exact mem_union_left _ (p (mem_inter.mpr ⟨(mem_inter.mp hit).1,j⟩))
  exact mem_union_right _ (q (mem_inter.mpr ⟨i,j⟩))

theorem Joined.fork (p : Joined k d l x z) (q : Joined k e r y w)
    (left : (GuideTree.fork B l r).Linked) (right : (GuideTree.fork D x y).Linked)
    (share : (B ∪ (l.names ∪ r.names)) ∩ (D ∪ (x.names ∪ y.names)) ⊆ A)
    (root : B ∩ A = D ∩ A) (a : l.names ∩ A = x.names ∩ A)
    (b : r.names ∩ A = y.names ∩ A) (cap : (B ∪ D).card ≤ k+1) :
    Joined k (d+e+1) (.fork B l r) (.fork D x y) (.fork (B ∪ D) z w) := by
  obtain ⟨_,_,ul,ur,both⟩ := left
  obtain ⟨_,_,ux,uy,meet⟩ := right
  refine ⟨rfl,?_,⟨p.linked,q.linked,?_,?_,?_⟩,small_fork.mpr ⟨cap,p.small,q.small⟩,
    .fork subset_union_left p.first q.first,.fork subset_union_right p.second q.second,?_⟩
  · simp only [GuideTree.names,p.names,q.names]
    ac_rfl
  · rw [p.names,p.root]
    exact joint_link ((inter_subset_inter (union_subset_union subset_rfl subset_union_left)
      (union_subset_union subset_rfl subset_union_left)).trans share) a ul ux root
  · rw [q.names,q.root]
    exact joint_link ((inter_subset_inter (union_subset_union subset_rfl subset_union_right)
      (union_subset_union subset_rfl subset_union_right)).trans share) b ur uy root
  · rw [p.names,q.names]
    exact joint_link ((inter_subset_inter subset_union_right subset_union_right).trans share)
      b both meet a
  have := p.count
  have := q.count
  simp only [forks]
  omega

theorem Joined.hide (p : Joined k d g h z) (v : (GuideTree.fork g.bag g w).Linked)
    (sm : Small k w) (off : w.names ∩ A ⊆ g.bag) (share : w.names ∩ h.names ⊆ A) :
    Joined k d (.fork g.bag g w) h (.fork z.bag z w) := by
  have cross : z.bag ∩ w.names ⊆ g.bag := by
    rw [p.root]
    intro u m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact (mem_union.mp a).elim id fun i =>
      off (mem_inter.mpr ⟨b,share (mem_inter.mpr ⟨b,h.bag_subset_names i⟩)⟩)
  have up : g.bag ⊆ z.bag := by rw [p.root]; exact subset_union_left
  refine ⟨p.root,?_,⟨p.linked,v.2.1,inter_subset_left,?_,?_⟩,small_fork.mpr
    ⟨p.small _ (by cases z <;> simp [GuideTree.bag,GuideTree.bags]),p.small,sm⟩,
    .fork up p.first (.refl _),?_,?_⟩
  · rw [GuideTree.names,GuideTree.names,union_eq_right.mpr
      (z.bag_subset_names.trans subset_union_left),union_eq_right.mpr
      (g.bag_subset_names.trans subset_union_left),p.names]
    ac_rfl
  · exact (subset_inter cross inter_subset_right).trans v.2.2.2.1
  · rw [p.names]
    intro u m
    obtain ⟨a,b⟩ := mem_inter.mp m
    apply up
    exact (mem_union.mp a).elim (fun i => v.2.2.2.2 (mem_inter.mpr ⟨i,b⟩))
      (fun i => off (mem_inter.mpr ⟨b,share (mem_inter.mpr ⟨b,i⟩)⟩))
  · intro W m
    obtain ⟨Q,j,sub⟩ := p.second W m
    exact ⟨Q,mem_insert_of_mem (mem_union_left _ j),sub⟩
  have := p.count
  simp only [forks]
  omega

end HasseJump.Frontier.Detour.Leaf.Port
