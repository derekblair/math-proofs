namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem alternate_hex_from_two_sides [Fintype V] [Fintype I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : I → List V)
    (adj : ∀ i a b, (a,b) ∈ rawPairs (r i) → G.Adj a b)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s=e} = 2)
    (i : I) (a b : V) (h6 : (r i).length=6) (hn : (r i).Nodup)
    (touch : Touch (r i) a b) :
    ∃ j, j≠i ∧ Touch (r j) a b := by
  classical
  suffices aux : ∀ x y : V, (x,y)∈rawPairs (r i) → ∃ j, j≠i ∧ Touch (r j) x y by
    rcases touch with h|h
    · exact aux a b h
    · obtain ⟨j,hji,ht⟩ := aux b a h
      exact ⟨j,hji,ht.symm⟩
  intro x y hp
  obtain ⟨k,hk,h⟩ := List.getElem_of_mem hp
  have ka : k < (r i).length := by
    change k < (pairs (r i)).length at hk
    simpa only [pairs_length] using hk
  let s : Slot r := ⟨i,⟨k,ka⟩⟩
  have he : sidePair r s = some (x,y) := by
    change (rawPairs (r i))[k]? = _
    rw [List.getElem?_eq_getElem hk,h]
  obtain ⟨t,⟨hts,htedge⟩,_⟩ := other_of_two (slotEdge G r adj) two s
  have phys := (physical_iff_slotEdge G r adj s t).mpr htedge
  refine ⟨t.1,fun he' => hts (one_hex_occurrence r h6 hn he' phys),?_⟩
  obtain ⟨p,q,hs,hq⟩ := phys
  rw [he] at hs
  cases hs
  rcases hq with hq|hq
  · exact .inl (List.mem_of_getElem? hq)
  · exact .inr (List.mem_of_getElem? hq)

#print axioms alternate_hex_from_two_sides
end ChartGates
