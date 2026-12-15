namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem actual_short_mixed_rules [Fintype V] [Fintype I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : I→List V)
    (adj : ∀ i a b, (a,b)∈rawPairs (r i) → G.Adj a b)
    (cube : ∀ v, G.degree v=3)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s=e}=2)
    (nb : ∀ s, vertex r ((step r).symm s)≠vertex r (step r s))
    (lo : ∀ i, 2≤(r i).length)
    (simple : ∀ i, ((r i).length=5 ∨ (r i).length=6) → (r i).Nodup)
    (proper : ∀ i j, i≠j → ((r i).length=5 ∨ (r i).length=6) →
      ((r j).length=5 ∨ (r j).length=6) → ProperFaces (r i) (r j))
    (ids : List I) (hn : ids.Nodup)
    (short : ∀ i∈ids, (r i).length=5∨(r i).length=6) :
    MixedFlowerRules G.Adj (ids.map r) := by
  constructor
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact simple i (short i hi)
  · apply pairwise_map_output
    induction ids with
    | nil => exact List.Pairwise.nil
    | cons i ids ih =>
      obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih hn (fun j hj => short j (List.mem_cons_of_mem _ hj))⟩
      intro j hj
      exact proper i j (fun he => hne (he.symm ▸ hj)) (short i (by simp))
        (short j (List.mem_cons_of_mem _ hj))
  · exact disk_wedges_from_two_edge_sides G r adj cube two nb lo ids hn
  · exact selected_edge_multiplicity G r adj two ids hn
  · intro p hp a b e
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact adj i a b e

#print axioms actual_short_mixed_rules
end ChartGates
