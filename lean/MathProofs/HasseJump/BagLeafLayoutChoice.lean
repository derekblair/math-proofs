import MathProofs.HasseJump.BagLeafLayoutCut

/-! # Routing representatives down a region of affordable edges

Start at any guide node and retain an edge below it precisely when
the empty-mask price fits. At an occurrence of the representative,
descend only on a strict demand. Away from the occurrence subtree
follow the unique branch containing the name. Leastness of the cuts
prevents conflicting demands at sibling edges, and a demand below an
edge is already visible at that edge.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide

variable {n a : ℕ} {G : Fin n → Fin n → Bool} {B P U D : Area n}
  {g l r : GuideTree n} {rep : Fin n → Fin n} {x : Fin n}

def edgeCut (G : Fin n → Fin n → Bool) (B : Area n) (g : GuideTree n) :=
  choose G g.names (B ∩ g.bag)

def toll (G : Fin n → Fin n → Bool) (B : Area n) (g : GuideTree n) :=
  price G g.names (B ∩ g.bag) ∅

theorem edge_cost : cost (edgeCut G B g) = toll G B g := choose_cost _ _ _

theorem edge_fits : Fits G (g.names \ (B ∩ g.bag)) (univ \ g.names) (edgeCut G B g) :=
  (choose_first _ _ _).opt.fits

/-- The names occurring before leaving the component of the root. -/
def localNames (G : Fin n → Fin n → Bool) (a : ℕ) : GuideTree n → Area n
  | .tip B => B
  | .fork B l r => B ∪
      ((if toll G B l ≤ a then localNames G a l else ∅) ∪
       (if toll G B r ≤ a then localNames G a r else ∅))

def attached (G : Fin n → Fin n → Bool) (a : ℕ) (B : Area n) (g : GuideTree n) :=
  if toll G B g ≤ a then localNames G a g else ∅

theorem local_fork : localNames G a (.fork B l r) =
    B ∪ (attached G a B l ∪ attached G a B r) := by rw [localNames]; rfl

theorem bag_local (g : GuideTree n) : g.bag ⊆ localNames G a g := by
  cases g with
  | tip => exact subset_rfl
  | fork => rw [local_fork]; exact subset_union_left

theorem attached_sub : attached G a B g ⊆ g.names := by
  have aux (t : GuideTree n) : localNames G a t ⊆ t.names := by
    induction t with
    | tip => exact subset_rfl
    | fork C u v iu iv =>
      rw [localNames,GuideTree.names]
      refine union_subset_union subset_rfl (union_subset_union ?_ ?_)
      · split
        · exact iu
        exact empty_subset _
      split
      · exact iv
      exact empty_subset _
  unfold attached
  split
  · exact aux g
  exact empty_subset _

def assigned (G : Fin n → Fin n → Bool) (a : ℕ) (rep : Fin n → Fin n)
    (D B : Area n) (g : GuideTree n) : Area n :=
  D.filter fun v => rep v ∈ attached G a B g ∧ (rep v ∉ B ∨ rep v ∉ (edgeCut G B g).2)

theorem assigned_sub : assigned G a rep D B g ⊆ D := filter_subset _ _

theorem assigned_left (h : x ∈ assigned G a rep D B g) : rep x ∈ (edgeCut G B g).1 := by
  obtain ⟨_,i,off | strict⟩ := mem_filter.mp h
  · exact edge_fits.left (mem_sdiff.mpr ⟨attached_sub i,fun p => off (mem_inter.mp p).1⟩)
  exact (edge_fits.sep.cover _).resolve_right strict

theorem edge_opposite (sym : ∀ u v, G u v = G v u) (link : (GuideTree.fork B l r).Linked) :
    Below (edgeCut G B l) (edgeCut G B r).swap := by
  obtain ⟨_,_,ul,ur,meet⟩ := link
  apply choose_opposite sym
  · intro x hx
    obtain ⟨i,off⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun j => off ?_⟩
    have b := meet (mem_inter.mpr ⟨i,j⟩)
    exact mem_inter.mpr ⟨b,ul (mem_inter.mpr ⟨b,i⟩)⟩
  intro x hx
  obtain ⟨j,off⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_univ _,fun i => off ?_⟩
  have b := meet (mem_inter.mpr ⟨i,j⟩)
  exact mem_inter.mpr ⟨b,ur (mem_inter.mpr ⟨b,j⟩)⟩

theorem assigned_apart (sym : ∀ u v, G u v = G v u) (link : (GuideTree.fork B l r).Linked) :
    Disjoint (assigned G a rep D B l) (assigned G a rep D B r) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have both := edge_opposite sym link
  have b := link.2.2.2.2 (mem_inter.mpr
    ⟨attached_sub (mem_filter.mp hx).2.1,attached_sub (mem_filter.mp hy).2.1⟩)
  exact ((mem_filter.mp hy).2.2.resolve_left (fun h => h b)) (both.1 (assigned_left hx))

/-- An incoming demand is propagated to each child by nesting. -/
theorem edge_below (sub : l.names ⊆ g.names) (top : g.bag = B)
    (lift : B ∩ l.names ⊆ l.bag) : Below (edgeCut G B l) (edgeCut G P g) := by
  refine choose_nested G ?_ sub
  intro x hx
  obtain ⟨i,off⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨sub i,fun m => off ?_⟩
  have b : x ∈ B := top ▸ (mem_inter.mp m).2
  exact mem_inter.mpr ⟨b,lift (mem_inter.mpr ⟨b,i⟩)⟩

theorem assigned_right (cheap : toll G B l ≤ a)
    (lift : B ∩ l.names ⊆ l.bag) (meet : l.names ∩ r.names ⊆ B)
    (host : ∀ v ∈ D, rep v ∈ B ∪ (attached G a B l ∪ attached G a B r))
    (outside : ∀ v ∈ U, v ∉ D → rep v ∈ (edgeCut G B l).2)
    (m : x ∈ U) (out : x ∉ assigned G a rep D B l) : rep x ∈ (edgeCut G B l).2 := by
  by_contra strict
  have dx : x ∈ D := by
    by_contra off
    exact strict (outside x m off)
  have i : rep x ∈ l.names := by
    by_contra off
    exact strict (edge_fits.right (mem_sdiff.mpr ⟨mem_univ _,off⟩))
  refine out (mem_filter.mpr ⟨dx,?_,.inr strict⟩)
  by_cases b : rep x ∈ B
  · rw [attached,ite_eq_left cheap]
    exact bag_local l (lift (mem_inter.mpr ⟨b,i⟩))
  rcases mem_union.mp ((mem_union.mp (host x dx)).resolve_left b) with h | h
  · exact h
  exact (b (meet (mem_inter.mpr ⟨i,attached_sub h⟩))).elim

theorem unassigned_local (host : ∀ v ∈ D, rep v ∈ localNames G a (.fork B l r)) :
    ∀ x ∈ D \ (assigned G a rep D B l ∪ assigned G a rep D B r), rep x ∈ B := by
  intro x hx
  obtain ⟨dx,off⟩ := mem_sdiff.mp hx
  have h := host x dx
  rw [local_fork] at h
  by_contra miss
  rcases mem_union.mp ((mem_union.mp h).resolve_left miss) with i | j
  · exact off (mem_union_left _ (mem_filter.mpr ⟨dx,i,.inl miss⟩))
  exact off (mem_union_right _ (mem_filter.mpr ⟨dx,j,.inl miss⟩))

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
