namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem edgeMatch_iff_mk (a b : V) (p : V×V) :
    edgeMatch a b p = true ↔ Sym2.mk p = Sym2.mk (a,b) := by
  obtain ⟨x,y⟩ := p
  simp [edgeMatch,Sym2.eq_iff]

theorem selected_edge_multiplicity [Fintype V] [Fintype I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : I → List V)
    (adj : ∀ i a b, (a,b) ∈ rawPairs (r i) → G.Adj a b)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s=e} = 2)
    (ids : List I) (hn : ids.Nodup) (a b : V) :
    (((ids.map r).flatMap rawPairs).filter (edgeMatch a b)).length≤2 := by
  classical
  have e := flatMap_map_comm r (slotPair r) (edgeSlotsOf r) rawPairs ids
    (fun i => pairs_from_edgeSlotsOf r i)
  rw [e,List.filter_map,List.length_map]
  let chosen := (ids.flatMap (edgeSlotsOf r)).filter (fun s => edgeMatch a b (slotPair r s))
  change chosen.length≤2
  by_cases emp : chosen = []
  · simp [emp]
  · have hx : ∃ x, x∈chosen := by
      cases hc : chosen with
      | nil => exact False.elim (emp hc)
      | cons x rest => exact ⟨x,by simp [hc]⟩
    obtain ⟨x,xmem⟩ := hx
    let q := slotEdge G r adj x
    have hq : (q : Sym2 V) = Sym2.mk (a,b) :=
      (edgeMatch_iff_mk a b _).mp (List.mem_filter.mp xmem).2
    have sub : chosen.toFinset ⊆ Finset.univ.filter (fun s => slotEdge G r adj s=q) := by
      intro s hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Subtype.ext ?_⟩
      have lmem := List.mem_toFinset.mp hs
      have mm := (edgeMatch_iff_mk a b _).mp (List.mem_filter.mp lmem).2
      exact mm.trans hq.symm
    have eq : (Finset.univ.filter (fun s => slotEdge G r adj s=q)).card=2 := by
      rw [← Fintype.card_subtype]
      exact two q
    have nd : chosen.Nodup := (edgeSlotsOf_nodup r ids hn).filter _
    have res := Finset.card_le_card sub
    rwa [List.toFinset_card_of_nodup nd,eq] at res

#print axioms selected_edge_multiplicity
end ChartGates
