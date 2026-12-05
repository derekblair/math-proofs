namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

structure HexDiskData (R : V→V→Prop) (ring : I→List V) : Prop where
  simple : ∀ i, (ring i).length=6 → (ring i).Nodup
  oppositeSide : ∀ i a b, (ring i).length=6 → Touch (ring i) a b →
    ∃ j, j≠i ∧ Touch (ring j) a b
  diskWedges : ∀ ids : List I, ids.Nodup → (∀ i∈ids,(ring i).length=6) →
    ((ids.map ring).flatMap rawWedges).Pairwise (fun a b => ¬WedgeConflict a b)
  sideMultiplicity : ∀ ids : List I, ids.Nodup → (∀ i∈ids,(ring i).length=6) →
    ∀ a b, (((ids.map ring).flatMap rawPairs).filter (edgeMatch a b)).length≤2
  adjacency : ∀ i a b, (a,b)∈rawPairs (ring i) → R a b


theorem HexDiskData.toIncidence {G : SimpleGraph V} {ring : I→List V}
    (h : HexDiskData G.Adj ring) (hd : DegreeAtMostThree G.Adj)
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 6 ≤ w.length) :
    HexIncidence G.Adj ring := by
  refine ⟨h.simple,h.oppositeSide,?_,h.diskWedges,h.sideMultiplicity,h.adjacency⟩
  intro i j hne hi hj
  have hx : [i,j].Nodup := by simp [hne]
  have all6 : ∀ k∈[i,j], (ring k).length=6 := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl
    · exact hi
    · exact hj
  have H := hex_pair_proper_or_short G hd (ring i) (ring j) hi hj
    (h.simple i hi) (h.simple j hj) (h.diskWedges [i,j] hx all6)
    (by
      intro p hp a b he
      rcases List.mem_map.mp (show p∈[i,j].map ring from hp) with ⟨k,_,rfl⟩
      exact h.adjacency k a b he)
  exact H.resolve_right (by
    rintro ⟨u,w,hw,_,hlen⟩
    have ge := girth u w hw
    omega)

#print axioms HexDiskData.toIncidence
end ChartGates
namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

set_option maxHeartbeats 3000000 in
theorem dyadic_of_finite_hex_disk_data [Fintype V] [Fintype I] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : I → List V) (h : HexDiskData G.Adj r)
    (cube : ∀ v, G.degree v = 3)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : EGCellCounts.Slot r // EGCellCounts.slotEdge G r h.adjacency s=e} = 2)
    (lower : ∀ i, 6 ≤ (r i).length)
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 6 ≤ w.length)
    (large : 56 * max 0 (-EGCellCounts.eulerCharacteristic G r) < (Fintype.card V : Int)) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (c.length=8 ∨ c.length=16) := by
  classical
  let inc := h.toIncidence (degree_three_chart G cube) girth
  have two' : ∀ e : G.edgeSet,
      Fintype.card {s : EGCellCounts.Slot r // EGCellCounts.slotEdge G r inc.adjacency s=e} = 2 :=
    two
  obtain ⟨u,c,hc,hlen⟩ := dyadic_of_finite_face_incidence G r inc cube two' lower large
  refine ⟨u,c,hc,hlen.resolve_left ?_⟩
  have gg := girth u c hc
  omega

#print axioms dyadic_of_finite_hex_disk_data
end ChartGates
