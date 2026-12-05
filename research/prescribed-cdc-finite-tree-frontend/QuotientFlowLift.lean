import FlowOnTree

namespace MarkedTreeCut.TreeOrientation

open SimpleGraph
open scoped BigOperators
universe u v w
variable {V : Type u} {G : SimpleGraph V} [Fintype V]
variable {L : Type v} {C : Type w} [AddCommGroup C] [DecidableEq L]
variable {ht : G.IsTree} {r : V}

noncomputable def edgeColor (ht : G.IsTree) (r : V) (c : V → C) (x y : V) : C :=
  if depth ht r x < depth ht r y then c y else c x

omit [Fintype V] [AddCommGroup C] in
theorem edgeColor_symm (c : V → C) {x y : V} (h : G.Adj x y) :
    edgeColor ht r c x y = edgeColor ht r c y x := by
  rcases adjacent_depth ht r h with h|h
  · have ha : depth ht r x < depth ht r y := by omega
    have hb : ¬depth ht r y < depth ht r x := by omega
    simp [edgeColor,ha,hb]
  · have ha : ¬depth ht r x < depth ht r y := by omega
    have hb : depth ht r y < depth ht r x := by omega
    simp [edgeColor,ha,hb]

omit [AddCommGroup C] in
theorem child_edgeColor (c : V → C) {x y : V}
    (h : y ∈ children ht r x) : edgeColor ht r c x y = c y := by
  have h' := ((mem_children ht r x y).mp h).2
  have hp : depth ht r x < depth ht r y := by omega
  simp [edgeColor,hp]

variable [∀ v, Fintype (G.neighborSet v)]

/-- An abstract zero-demand branch flow gives literal symmetric, nonzero
edge colors on the uncontracted spanning tree, balanced at original
degree-three vertices and by mark over the degree-one leaves. -/
theorem lift_zero_stem (twice : ∀ a : C, a+a=0) (m : V → L)
    {x : V} {t : Branch V}
    (hh : ∀ y, G.Adj r y ↔ y=x)
    (shape : Shape ht r x t)
    {a : C} (flow : ProfileFits (.leaf (m r)) (relabel m t) a 0) :
    ∃ c : V → C,
      (∀ v w, G.Adj v w → edgeColor ht r c v w = edgeColor ht r c w v ∧
        edgeColor ht r c v w ≠ 0) ∧
      (∀ v, v ≠ r → G.degree v = 3 → ∑ w ∈ G.neighborFinset v, edgeColor ht r c v w = 0) ∧
      pointFlux (m r) (edgeColor ht r c r x) + graphFlux m c t = 0 := by
  classical
  obtain ⟨f,g,hf,hg,hs⟩ := flow
  have hf' := dp_complete hf
  change a≠0 ∧ f=pointFlux (m r) a at hf'
  obtain ⟨_,rfl⟩ := hf'
  obtain ⟨c,hr,hi,hg'⟩ := shape.liftFlow m hg
  have desc (z : V) (hne : r≠z) : Below ht r x z := by
    obtain ⟨y,hy,hy'⟩ := (below_root ht r z).first_step hne
    obtain rfl := (hh y).mp ((mem_children ht r r y).mp hy).1
    exact hy'
  have child_ne {v w : V} (h : w ∈ children ht r v) : r≠w := by
    intro he
    subst w
    have hd := ((mem_children ht r v r).mp h).2
    rw [depth_self] at hd
    omega
  refine ⟨c,?_,?_,?_⟩
  · intro v w hadj
    have hsym := edgeColor_symm (ht:=ht) (r:=r) c hadj
    refine ⟨hsym,?_⟩
    rcases adjacent_depth ht r hadj with hd|hd
    · have hc := (mem_children ht r v w).mpr ⟨hadj,hd⟩
      rw [child_edgeColor c hc]
      exact hi.1 w (desc w (child_ne hc))
    · have hc := (mem_children ht r w v).mpr ⟨hadj.symm,hd⟩
      rw [hsym,child_edgeColor c hc]
      exact hi.1 v (desc v (child_ne hc))
  · intro z hzr hdeg
    obtain ⟨p,hp,hdepth⟩ := predecessor_exists ht hzr.symm
    have hsub := children_sdiff_parent ht r hp hdepth
    have hpar : p ∉ children ht r z := by
      rw [hsub]
      simp
    have hall : G.neighborFinset z = insert p (children ht r z) := by
      ext i
      rw [hsub]
      by_cases hh : i=p
      · subst i
        simp [hp.symm]
      · simp [hh]
    rw [hall,Finset.sum_insert hpar]
    have hpc := (mem_children ht r p z).mpr ⟨hp,hdepth⟩
    rw [edgeColor_symm c hp.symm,child_edgeColor c hpc]
    have hsum : ∑ i ∈ children ht r z, edgeColor ht r c z i =
        ∑ i ∈ children ht r z, c i :=
      Finset.sum_congr rfl (fun i hi => child_edgeColor c hi)
    rw [hsum]
    have hc := children_card_succ ht hzr.symm
    have hbal := hi.2 z (desc z hzr.symm) (by omega)
    rw [←hbal,twice]
  · have hxr : x ∈ children ht r r := by
      rw [children_root,mem_neighborFinset]
      exact (hh x).mpr rfl
    rwa [child_edgeColor c hxr,hr,hg']

#print axioms lift_zero_stem
end MarkedTreeCut.TreeOrientation
