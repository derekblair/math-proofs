import SolverLift

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
open scoped BigOperators
universe u v w
variable {V : Type u} {G : SimpleGraph V} [Fintype V]
variable {L : Type v} {A : Type w} [AddCommGroup A] [DecidableEq L]
variable {ht : G.IsTree} {r : V}
variable [∀ v, Fintype (G.neighborSet v)]

theorem nonroot_leaf_value (c : V → A) {z : V} (hz : r≠z) (deg : G.degree z=1) :
    (∑ u ∈ G.neighborFinset z, edgeColor ht r c z u) = c z := by
  classical
  obtain ⟨p,hp,dp⟩ := predecessor_exists ht hz
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree z).trans deg)
  have hmem : p ∈ G.neighborFinset z := (G.mem_neighborFinset z p).mpr hp.symm
  have ep : p=u := by simpa [hu] using hmem
  subst u
  rw [hu,Finset.sum_singleton,edgeColor_symm c hp.symm]
  exact child_edgeColor c ((mem_children ht r p z).mpr ⟨hp,dp⟩)

theorem leafList_exact {x : V} {t : Branch V}
    (hh : ∀ y, G.Adj r y ↔ y=x) (shape : Shape ht r x t) :
    ∀ z, z ∈ leafList t ↔ z≠r ∧ G.degree z=1 := by
  classical
  intro z
  rw [shape.leaf_iff]
  have dr := ((mem_children ht r r x).mp ((unique_stem_child (ht:=ht) hh x).mpr rfl)).2
  constructor
  · rintro ⟨hz,n⟩
    have hz' : z≠r := by
      intro h
      subst z
      have hle := hz.depth_le
      omega
    have hd := children_card_succ ht hz'.symm
    exact ⟨hz',by omega⟩
  · rintro ⟨hz,hd⟩
    obtain ⟨y,hy,hy'⟩ := (below_root ht r z).first_step hz.symm
    obtain rfl := (unique_stem_child (ht:=ht) hh y).mp hy
    have hs := children_card_succ ht hz.symm
    exact ⟨hy',by omega⟩

omit [Fintype V] in
private theorem finset_map_sum {B : Type*} [AddCommMonoid B] [DecidableEq V] (f : V→B)
    (l : List V) (hn : l.Nodup) :
    (∑ a ∈ l.toFinset, f a) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have hn' := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hn'.1),ih hn'.2]
    rfl

/-- The abstract grouped leaf load is the actual incidence sum for
all physical degree-one vertices, including the chosen root. -/
theorem leaf_flux_eq_physical (m : V→L) (c : V→A) {x : V} {t : Branch V}
    (hr : G.degree r=1) (hh : ∀ y, G.Adj r y ↔ y=x)
    (shape : Shape ht r x t) :
    (∑ z ∈ Finset.univ.filter (fun z : V => G.degree z=1),
        pointFlux (m z) (∑ u ∈ G.neighborFinset z, edgeColor ht r c z u)) =
      pointFlux (m r) (edgeColor ht r c r x) + graphFlux m c t := by
  classical
  let s := (leafList t).toFinset
  have mem (z : V) : z∈s ↔ z≠r ∧ G.degree z=1 :=
    List.mem_toFinset.trans (leafList_exact hh shape z)
  have he : Finset.univ.filter (fun z : V => G.degree z=1) = insert r s := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem]
    by_cases hz : z=r
    · subst z; simp [hr]
    · simp [hz]
  have hs : r∉s := fun h => (mem r).mp h |>.1 rfl
  have nr : G.neighborFinset r = {x} := by
    ext z
    rw [mem_neighborFinset,Finset.mem_singleton,hh]
  rw [he,Finset.sum_insert hs,nr,Finset.sum_singleton,add_right_inj]
  unfold graphFlux
  rw [←finset_map_sum _ _ shape.leaf_nodup]
  apply Finset.sum_congr rfl
  intro z hz
  have h := (mem z).mp hz
  rw [nonroot_leaf_value c h.1.symm h.2]

#print axioms leaf_flux_eq_physical
end MarkedTreeCut.TreeOrientation
