import MathProofs.HasseJump.BagLeafArrowExpose

/-! # Removing avoidable names from the retained tree

Delete a residual component from both trees, keeping the attachment
bag. Outside this bag no remaining name has a neighbour in the removed
component. Reinsert the whole component using an unrestricted row.
Its attachment consumes no position of the target.
-/

namespace HasseJump.Frontier.Detour.Leaf.Mark
open Finset Guide Select.Fatness

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U A B C D : Area n}
  {g z : GuideTree n} {s : Target n} {x : Fin n}

theorem trim_host (m : B ∈ g.bags) (keep : B ⊆ D) :
    B ∈ (Select.Fatness.copy D ∅ g).bags := by
  obtain ⟨p,t,h,bag⟩ := GuideTree.position_of_bag m
  have pos : (Select.Fatness.copy D ∅ g).at p = some (Select.Fatness.copy D ∅ t) := by
    rw [copy_at,h,Option.map_some]
  have host := GuideTree.bag_at pos
  rwa [copy_bag,inter_empty,union_empty,bag,inter_eq_left.mpr keep] at host

theorem trim_covers (D : Area n) (cov : z.Covers G) : (Select.Fatness.copy D ∅ z).Covers G := by
  intro i hi j hj e
  rw [copy_names] at hi hj
  obtain ⟨a,b⟩ := mem_inter.mp hi
  obtain ⟨c,d⟩ := mem_inter.mp hj
  obtain ⟨Q,m,u,v⟩ := cov i a j c e
  obtain ⟨R,h,keep⟩ := copy_bags D ∅ m
  exact ⟨R,h,keep (mem_inter.mpr ⟨u,b⟩),keep (mem_inter.mpr ⟨v,d⟩)⟩

theorem Witness.trim_ready (sym : ∀ x y, G x y = G y x) (w : Witness G U A k s g z)
    (m : B ∈ g.bags) (keep : B ⊆ U \ C) (closed : ClosedAt G U B (B ∪ C)) :
    Ready G U A k (Select.Fatness.copy (U \ C) ∅ g) (Select.Fatness.copy (U \ C) ∅ z) := by
  have names : (Select.Fatness.copy (U \ C) ∅ z).names = U \ C := by
    rw [copy_names,w.all,union_empty,inter_eq_right.mpr sdiff_subset]
  refine ⟨w.grafts.trim _,copy_linked _ _ w.linked,names.le.trans sdiff_subset,?_,?_,
    trim_covers _ w.edges⟩
  · rw [names,copy_names,union_empty]
    exact inter_subset_right
  intro i hi j e
  rw [names] at hi ⊢
  obtain ⟨d,miss⟩ := mem_sdiff.mp hi
  have off : i ∉ B := fun h => miss (GuideTree.subset_names_of_bag (trim_host m keep) h)
  refine mem_sdiff.mpr ⟨(induced_iff.mp e).2.1,?_⟩
  intro jc
  have jb : j ∉ B := fun h => (mem_sdiff.mp (keep h)).2 jc
  have old := closed j (mem_sdiff.mpr ⟨mem_union_right _ jc,jb⟩) i
    (by rw [induced_sym sym j i]; exact e)
  exact (mem_sdiff.mp d).2 ((mem_union.mp old).resolve_left off)

theorem Witness.reduce (sym : ∀ x y, G x y = G y x) (w : Witness G U A k s g z)
    (m : B ∈ g.bags) (hx : x ∈ U) (off : x ∉ B)
    (away : Disjoint (sideOf (induced G U) univ B x) A) (real : x ∈ g.names) :
    ∃ b t, Witness G U A k s b t ∧ b.names.card < g.names.card := by
  let C := sideOf (induced G U) univ B x
  let D := U \ C
  have sub := fits_subset w.fit
  have keep : B ⊆ D := by
    intro i hi
    exact mem_sdiff.mpr ⟨sub (GuideTree.subset_names_of_bag m hi),
      fun h => (mem_sdiff.mp (sideOf_subset _ _ _ h)).2 hi⟩
  have boundary : g.names ∩ A ⊆ D := by
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨sub a,fun h => disjoint_left.mp away h b⟩
  have ready := w.trim_ready sym m keep (component_closed sym off)
  obtain ⟨h,sm,v,eq⟩ := (mem_hidden sym).mp (w.hide_row sym m hx off)
  have root : h.bag = B := (Prod.mk.inj eq).1.symm
  have names : h.names = B ∪ C := (Prod.mk.inj eq).2.symm
  have mask : h.names ∩ A ⊆ B := by
    rw [names]
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact (mem_union.mp a).resolve_right fun c => disjoint_left.mp away c b
  have old : (Select.Fatness.copy D ∅ z).names = D := by
    rw [copy_names,w.all,union_empty,inter_eq_right.mpr (show D ⊆ U from sdiff_subset)]
  have meet : (Select.Fatness.copy D ∅ z).names ∩ h.names ⊆ B := by
    rw [old,names]
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact (mem_union.mp b).resolve_right (mem_sdiff.mp a).2
  obtain ⟨joined,full⟩ := ready.extend sym (trim_host m keep) v root sm mask meet
  refine ⟨_,_,⟨w.fit.trim boundary,joined.grafts,joined.linked,?_,joined.cover⟩,?_⟩
  · refine Subset.antisymm joined.inside ?_
    rw [full,old,names]
    intro i hi
    by_cases hit : i ∈ C
    · exact mem_union_right _ (mem_union_right _ hit)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hit⟩)
  rw [copy_names,union_empty]
  exact card_lt_card ⟨inter_subset_left,fun back =>
    (mem_sdiff.mp (mem_inter.mp (back real)).2).2 (mem_sideOf_self off)⟩

end HasseJump.Frontier.Detour.Leaf.Mark
