namespace ChartGates

universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem degree_three_chart [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cube : ∀ v, G.degree v = 3) : DegreeAtMostThree G.Adj := by
  classical
  intro u l hn hl
  have hh : l.toFinset ⊆ G.neighborFinset u := by
    intro v hv
    exact (G.mem_neighborFinset u v).mpr (hl v (List.mem_toFinset.mp hv))
  simpa [List.toFinset_card_of_nodup hn, G.card_neighborFinset_eq_degree,cube] using
    Finset.card_le_card hh

theorem physical_iff_slotEdge (G : SimpleGraph V) (r : I → List V)
    (adj : ∀ i a b, (a,b) ∈ rawPairs (r i) → G.Adj a b)
    (s t : EGCellCounts.Slot r) :
    samePhysicalSide r s t ↔ EGCellCounts.slotEdge G r adj s = EGCellCounts.slotEdge G r adj t := by
  unfold samePhysicalSide sidePair
  change (∃ a b, (EGCellCounts.pairs (r s.1))[s.2.val]? = some (a,b) ∧
    ((EGCellCounts.pairs (r t.1))[t.2.val]? = some (a,b) ∨
     (EGCellCounts.pairs (r t.1))[t.2.val]? = some (b,a))) ↔ _
  rw [EGCellCounts.slotPair_optional,EGCellCounts.slotPair_optional]
  simp only [Option.some.injEq]
  rw [Subtype.ext_iff]
  change _ ↔ Sym2.mk (EGCellCounts.slotPair r s) = Sym2.mk (EGCellCounts.slotPair r t)
  rw [Sym2.mk_eq_mk_iff]
  constructor
  · rintro ⟨a,b,hs,ht|ht⟩
    · exact .inl (hs.trans ht.symm)
    · exact .inr (hs.trans (congrArg Prod.swap ht).symm)
  · rintro (he|he)
    · exact ⟨_,_,rfl,.inl he.symm⟩
    · refine ⟨(EGCellCounts.slotPair r s).1,(EGCellCounts.slotPair r s).2,rfl,.inr ?_⟩
      simpa only [Prod.swap_swap] using (congrArg Prod.swap he).symm

set_option maxHeartbeats 3000000 in
theorem dyadic_of_finite_face_incidence [Fintype V] [Fintype I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : I → List V) (h : HexIncidence G.Adj r)
    (cube : ∀ v, G.degree v = 3)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : EGCellCounts.Slot r // EGCellCounts.slotEdge G r h.adjacency s=e} = 2)
    (lower : ∀ i, 6 ≤ (r i).length)
    (large : 56 * max 0 (-EGCellCounts.eulerCharacteristic G r) < (Fintype.card V : Int)) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (c.length=4 ∨ c.length=8 ∨ c.length=16) := by
  classical
  have counts := EGCellCounts.cubic_identities G r h.adjacency two cube
  apply dyadic_of_cubic_cell_counts G (degree_three_chart G cube) r h ?_ lower
     (EGCellCounts.eulerCharacteristic G r) counts.1 counts.2 large
  intro s
  obtain ⟨t,⟨hne,he⟩,huniq⟩ := EGCellCounts.other_of_two
    (EGCellCounts.slotEdge G r h.adjacency) two s
  exact ⟨t,⟨hne,(physical_iff_slotEdge G r h.adjacency s t).mpr he⟩,
    fun q hq => huniq q ⟨hq.1,(physical_iff_slotEdge G r h.adjacency s q).mp hq.2⟩⟩

#print axioms degree_three_chart
#print axioms physical_iff_slotEdge
#print axioms dyadic_of_finite_face_incidence
end ChartGates
