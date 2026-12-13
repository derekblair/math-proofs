

namespace HalinFringe
namespace PlaneBridge
variable {X : Type}

/-- An arbitrary actual edge deletion in the standalone plane Halin graph
has an explicit adjacency-preserving model map, injective on the active
addresses. The model is produced by proved re-rooting, not an input. -/
theorem Halin.without_edge_model (H : Halin X) (a b : X) (he : H.adj a b) :
    ∃ (M : RemovedEdgeModel) (f : V→X),
      (∀ x y, M.adj x y → H.without a b (f x) (f y)) ∧
      (∀ x y, Active M.adj x → Active M.adj y → f x=f y → x=y) := by
  let t : Plane X := .leaf H.firstLeaf
  let u := H.rest
  have hn : (t.vertices++u.vertices).Nodup := H.nodup
  have ho : 3≤(t.vertices++u.vertices).length := by
    have h := H.rest.vertices_nonleaf H.nontrivial
    change 3≤([H.firstLeaf]++H.rest.vertices).length
    simp
    omega
  rcases he with he|he
  · obtain ⟨l,r,hmark,hJ⟩ := extract_tree_edge t u a b he
    have hnr := hJ.vertices.nodup hn
    have hnz := nontrivial_of_join_order l r (by rw [←hJ.vertices.length_eq]; exact ho)
    refine ⟨.tree l.forget r.forget hnz,splitLabel l r,?_,?_⟩
    · intro x y hadj
      exact (erased_join_iff hJ a b _ _).mpr
        ((erased_mark_iff l r hmark _ _).mpr (split_embed l r hnr hnz x y hadj))
    · intro x y hx hy he
      exact splitLabel_inj l r hnr x y (split_active l r x hx) (split_active l r y hy) he
  · have ha := he.elim (fun h => (ring_support _ _ _ h).1)
      (fun h => (ring_support _ _ _ h).2)
    obtain ⟨r,hJ⟩ := extract_leaf t u a ha
    have hnr : (a::r.vertices).Nodup := hJ.vertices.nodup hn
    have hnz : r.forget≠.leaf :=
      (nontrivial_of_join_order (.leaf a) r (by rw [←hJ.vertices.length_eq]; exact ho)).resolve_left
        (fun h => h rfl)
    have hb := Plane.outer_incidence a b r hnr ((hJ.outer a b).mp he)
    have hex : ∃ s, b=dead s r := hb.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    obtain ⟨s,hs⟩ := hex
    refine ⟨.exterior r.forget hnz s,slitLabel a r,?_,?_⟩
    · intro x y hadj
      exact (erased_join_iff hJ a b _ _).mpr (hs.symm ▸ slit_embed a r hnr hnz s x y hadj)
    · intro x y hx hy he
      exact slitLabel_inj a r hnr x y (slit_active_support r s x hx)
        (slit_active_support r s y hy) he

#print axioms Halin.without_edge_model
end PlaneBridge
end HalinFringe
