import MathProofs.HasseJump.BagLeafArrowOccupied

/-! # Recovering exactly the prescribed marks and local tests

Here the graph determines all occupied positions from the proposed
bags. In particular a component free of boundary names must be neutral
even when another position has already been chosen to host its piece.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide Profile.Arrow

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A W : Area n}
  {g z : GuideTree n} {s : Target n} {x y : Fin n}
  {I : Type} {d : I → I → ℕ} {B : I → Area n}

def Prescribed (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ)
    (d : I → I → ℕ) (B : I → Area n) (f : Fin n → I → I) :=
  Rules G U A k d B f ∧ ∀ x ∈ U, ∀ i, f x i = i ↔ Occupied G U A (B i) x

theorem Indexing.positions [DecidableEq I] {i : I} {P : Finset I} (q : Indexing d B i P g) :
    ∀ V ∈ g.bags, ∃ j ∈ P, B j = V := by
  induction q with
  | tip i => exact fun _ m => ⟨i,mem_singleton_self _,(mem_singleton.mp m).symm⟩
  | fork _ _ _ _ _ il ir =>
    intro V m
    rcases mem_insert.mp m with eq | h
    · exact ⟨_,mem_insert_self _ _,eq.symm⟩
    rcases mem_union.mp h with a | a
    · obtain ⟨j,t,e⟩ := il _ a
      exact ⟨j,mem_insert_of_mem (mem_union_left _ t),e⟩
    obtain ⟨j,t,e⟩ := ir _ a
    exact ⟨j,mem_insert_of_mem (mem_union_right _ t),e⟩

theorem Witness.occupied (sym : ∀ x y, G x y = G y x) (w : Witness G U A k s g z)
    (hx : x ∈ U) : ∃ V ∈ g.bags, Occupied G U A V x := by
  by_cases hit : x ∈ g.names
  · have find (t : GuideTree n) (h : x ∈ t.names) : ∃ V ∈ t.bags, x ∈ V := by
      induction t with
      | tip V => exact ⟨V,mem_singleton_self _,h⟩
      | fork V l r il ir =>
        rcases mem_union.mp h with a | a
        · exact ⟨V,mem_insert_self _ _,a⟩
        rcases mem_union.mp a with b | b
        · obtain ⟨Q,m,q⟩ := il b
          exact ⟨Q,mem_insert_of_mem (mem_union_left _ m),q⟩
        obtain ⟨Q,m,q⟩ := ir b
        exact ⟨Q,mem_insert_of_mem (mem_union_right _ m),q⟩
    obtain ⟨V,m,h⟩ := find g hit
    exact ⟨V,m,.inl h⟩
  have valid : Valid G U z := by
    refine ⟨w.all.le,w.linked,?_⟩
    intro i hi j e
    obtain ⟨_,a,b⟩ := induced_iff.mp e
    exact w.edges i (mem_sdiff.mp hi).1 j (w.all.symm ▸ a) b
  obtain ⟨V,m,h⟩ := lost sym w.grafts valid (w.all.symm ▸ hx) hit
  exact ⟨V,m,.inr h⟩

theorem adjacent_occ (sym : ∀ x y, G x y = G y x) (hx : x ∈ U) (hy : y ∈ U)
    (e : G x y = true) (off : x ∉ W) (p : Occupied G U A W x) : Occupied G U A W y := by
  by_cases m : y ∈ W
  · exact .inl m
  have i := sideOf_edge (induced_sym sym) (induced_iff.mpr ⟨hx,hy,e⟩)
    (mem_sideOf_self off) m ⟨x,mem_sdiff.mpr ⟨mem_univ _,off⟩,rfl⟩
  right
  rw [sideOf.same (induced_sym sym) (mem_sdiff.mpr ⟨mem_univ _,off⟩) i]
  exact p.resolve_left off

theorem Witness.meeting (sym : ∀ x y, G x y = G y x) (w : Witness G U A k s g z)
    (hx : x ∈ U) (hy : y ∈ U) (e : G x y = true) :
    ∃ V ∈ g.bags, Occupied G U A V x ∧ Occupied G U A V y := by
  by_cases l : x ∈ g.names
  · by_cases r : y ∈ g.names
    · obtain ⟨V,m,a,b⟩ := w.retained_edges x l y r e
      exact ⟨V,m,.inl a,.inl b⟩
    obtain ⟨V,m,a⟩ := w.occupied sym hy
    exact ⟨V,m,adjacent_occ sym hy hx (by rw [sym]; exact e)
      (fun h => r (GuideTree.subset_names_of_bag m h)) a,a⟩
  obtain ⟨V,m,a⟩ := w.occupied sym hx
  exact ⟨V,m,a,adjacent_occ sym hx hy e (fun h => l (GuideTree.subset_names_of_bag m h)) a⟩

theorem Witness.direct [DecidableEq I] [Fintype I] {i : I}
    (sym : ∀ x y, G x y = G y x) (w : Witness G U A k s g z)
    (p : Reduced G U A g) (tree : Metric d) (q : Indexing d B i univ g)
    (real : ∀ y, Interval d (fun j => y ∈ B j)) : ∃ f, Prescribed G U A k d B f := by
  classical
  have host (j : I) := q.host j (mem_univ _)
  have make (x : Fin n) : ∃ f, x ∈ U → Local d f ∧ ∀ j, f j = j ↔ Occupied G U A (B j) x := by
    by_cases hx : x ∈ U
    · obtain ⟨V,m,a⟩ := w.occupied sym hx
      obtain ⟨j,_,rfl⟩ := q.positions _ m
      obtain ⟨f,h⟩ := orient tree (p.interval sym host real x) ⟨j,a⟩
      exact ⟨f,fun _ => h⟩
    exact ⟨id,fun h => (hx h).elim⟩
  choose f hf using make
  have atFix := fun x h => (hf x h).2
  refine ⟨f,⟨fun x h => (hf x h).1,fun x h j m => (atFix x h j).mpr (.inl m),?_,?_,?_⟩,atFix⟩
  · intro x h j u _ a b
    exact ⟨fun m => p _ (host u) x (GuideTree.subset_names_of_bag (host j) m) ((atFix x h u).mp b),
      fun m => p _ (host j) x (GuideTree.subset_names_of_bag (host u) m) ((atFix x h j).mp a)⟩
  · intro x hx y hy e j u adj a
    obtain ⟨V,m,b,c⟩ := w.meeting sym hx hy e
    obtain ⟨v,_,rfl⟩ := q.positions _ m
    exact together tree (hf y hy).1 (hf x hx).1
      ⟨v,(atFix y hy v).mpr c,(atFix x hx v).mpr b⟩ adj a
  intro x hx j fix off
  have away := ((atFix x hx j).mp fix).resolve_left off
  refine ⟨?_,away,w.hide_row sym (host j) hx off⟩
  intro y hy
  apply (atFix y (sideOf_induced_subset hx hy) j).mpr
  right
  rwa [sideOf.same (induced_sym sym) (mem_sdiff.mpr ⟨mem_univ _,off⟩) hy]

end HasseJump.Frontier.Detour.Leaf.Mark
