
namespace EGRotation
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v}
theorem small_boundary_lt_five_impossible (G : SimpleGraph V) [BEq V] [LawfulBEq V]
    (r : I→List V) (adj : ∀ i a b, (a,b)∈pairs (r i) → G.Adj a b)
    (nb : ∀ x, vertex r ((step r).symm x) ≠ vertex r (step r x))
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 5≤w.length)
    (i : I) (hpos : 0<(r i).length) (hhi : (r i).length≤4) : False := by
  classical
  let n := (r i).length
  have ge (s : Slot r) : G.Adj (vertex r s) (vertex r (step r s)) := by
    apply adj s.1
    exact List.mem_of_getElem? ((slotPair_optional r s).trans
      (congrArg some (slotPair_vertices r s)))
  have h1 (k : Fin n) : (r i).get k ≠ (r i).get (cyclicStep k) := (ge ⟨i,k⟩).ne
  have h2 (k : Fin n) : (r i).get k ≠ (r i).get (cyclicStep (cyclicStep k)) := by
    simpa only [Equiv.symm_apply_apply] using nb (step r ⟨i,k⟩)
  by_cases hsmall : n≤2
  · exact no_one_two_boundary n hpos hsmall (r i).get h1 h2
  have h3 : 3≤n := by omega
  have inj := short_lists_nodup n h3 (Nat.le_trans hhi (by decide)) (r i).get h1 h2
  have nod := List.nodup_iff_injective_get.mpr inj
  let p := List.range n
  have plen : p.length=n := List.length_range
  let v0 := (r i).get ⟨0,hpos⟩
  let f : Nat→V := fun k => (r i).getD k v0
  have hF : p.map f=r i := by
    apply List.ext_getElem
    · simp [p,n]
    · intro k hk hk'
      simp only [p,f,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk',Option.getD_some]
  have hed := ChartGates.loose_edges_preserved [p] f G.Adj (fun _ _ h => G.symm h) (by
    intro l hl a b hab
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hl
    rw [hl,hF] at hab
    exact adj i a b hab)
  have hinj (a b : Nat)
      (ha : ∃ j, OppositeHexAtlas.ed a j∈OppositeHexAtlas.es [p])
      (hb : ∃ j, OppositeHexAtlas.ed b j∈OppositeHexAtlas.es [p]) :
      f a=f b → a=b := by
    obtain ⟨j,ha⟩ := ha
    obtain ⟨k,hb⟩ := hb
    have ham := ChartGates.edge_left_mem_flat [p] a j ha
    have hbm := ChartGates.edge_left_mem_flat [p] b k hb
    have hal : a<n := by simpa [p] using ham
    have hbl : b<n := by simpa [p] using hbm
    exact ChartGates.getD_inj_bounded (r i) v0 nod a b hal hbl
  obtain ⟨u,w,hw,hwl⟩ := OppositeHexAtlas.short_literal_to_walk G [p] p
    (by rwa [plen]) List.nodup_range
    (fun e he => (OppositeHexAtlas.chart_edge_mem [p] e).mpr ⟨p,by simp,he⟩) f (fun a ha b hb => hinj a b ha hb) hed
  have gg := girth u w hw
  rw [hwl,plen] at gg
  omega


theorem simple_pent_from_cycles (G : SimpleGraph V)
    (r : I→List V) (adj : ∀ i a b, (a,b)∈pairs (r i)→G.Adj a b)
    (nb : ∀ x, vertex r ((step r).symm x) ≠ vertex r (step r x))
    (i : I) (len : (r i).length=5) : (r i).Nodup := by
  let n := (r i).length
  have ge (s : Slot r) : G.Adj (vertex r s) (vertex r (step r s)) := by
    apply adj s.1
    exact List.mem_of_getElem? ((slotPair_optional r s).trans
      (congrArg some (slotPair_vertices r s)))
  have h1 (k : Fin n) : (r i).get k ≠ (r i).get (cyclicStep k) := (ge ⟨i,k⟩).ne
  have h2 (k : Fin n) : (r i).get k ≠ (r i).get (cyclicStep (cyclicStep k)) := by
    simpa only [Equiv.symm_apply_apply] using nb (step r ⟨i,k⟩)
  exact List.nodup_iff_injective_get.mpr
    (short_lists_nodup n (by simp [n,len]) (by simp [n,len]) (r i).get h1 h2)
#print axioms small_boundary_lt_five_impossible
#print axioms simple_pent_from_cycles
end EGRotation
namespace EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]
theorem hex_nodup_from_girth_five (G : SimpleGraph V) (r : I→List V)
    (adj : ∀ i a b, (a,b)∈pairs (r i) → G.Adj a b)
    (nb : ∀ x, vertex r ((step r).symm x) ≠ vertex r (step r x))
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 5 ≤ w.length)
    (i : I) (hi : (r i).length=6) : (r i).Nodup := by
  have ge (s : Slot r) : G.Adj (vertex r s) (vertex r (step r s)) := by
    apply adj s.1
    exact List.mem_of_getElem? ((slotPair_optional r s).trans
      (congrArg some (slotPair_vertices r s)))
  apply List.nodup_iff_injective_get.mpr
  apply hex_get_inj_of_local (r i).length hi
  · intro j
    exact (ge ⟨i,j⟩).ne
  · intro j
    simpa only [Equiv.symm_apply_apply] using nb (step r ⟨i,j⟩)
  · intro j he
    let s : Slot r := ⟨i,j⟩
    have ha := ge s
    have hb := ge (step r s)
    have hc := ge (step r (step r s))
    change vertex r s = vertex r (step r (step r (step r s))) at he
    rw [← he] at hc
    let q := SimpleGraph.Walk.cons hb (.cons hc .nil)
    have cycle : (SimpleGraph.Walk.cons ha q).IsCycle := by
      apply OppositeHexAtlas.simple_close_cons G ha q
      · rfl
      · simp [q,SimpleGraph.Walk.support,ha.ne,Ne.symm ha.ne,hb.ne,hc.ne]
      · exact Ne.symm hc.ne
    have lg := girth _ _ cycle
    change 5≤3 at lg
    omega


#print axioms hex_nodup_from_girth_five
end EGCellCounts


namespace EGRotation
open EGCellCounts
variable {V : Type*} [BEq V] [LawfulBEq V] (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

set_option maxHeartbeats 3000000 in
theorem girth_five_of_labelled_cycles {S : Type*} [Fintype S] [DecidableEq S]
    (R : letI := Classical.decEq V; Labelled.Data G (S:=S))
    (cube : ∀ v, G.degree v=3)
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 5≤w.length) :
    letI := Classical.decEq V
    let r := R.boundaries G
    56*max 0 (-eulerCharacteristic G r) +
      14*((Finset.univ.filter (fun i=>(r i).length=5)).card : Int) < (Fintype.card V : Int) →
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (c.length=8 ∨ c.length=16) := by
  classical
  dsimp only
  intro large
  let r := R.boundaries G
  by_cases c8 : ∃ u,∃ w : G.Walk u u,w.IsCycle ∧ w.length=8
  · obtain ⟨u,w,hw,l⟩ := c8
    exact ⟨u,w,hw,.inl l⟩
  have no8 (u) (w : G.Walk u u) (hw : w.IsCycle) : w.length≠8 :=
    fun h=>c8 ⟨u,w,hw,h⟩
  have lower (i : Face R.next) : 5 ≤ (r i).length := by
    by_contra! h
    have hr : (r i).length=size R.next i := rings_length _ _ _
    have hm : root R.next i ∈ R.next.support :=
      Equiv.Perm.mem_support.mpr (R.fixedFree _)
    have hc : root R.next i ∈ (R.next.cycleOf (root R.next i)).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl,hm⟩
    have pos : 0 < (r i).length := hr.symm ▸ Finset.card_pos.mpr ⟨_,hc⟩
    exact small_boundary_lt_five_impossible G r (R.boundary_adjacency G)
      (R.boundary_nonbacktracking G) girth i pos (by omega)
  have simple (i : Face R.next) (hi : (r i).length=5∨(r i).length=6) : (r i).Nodup := by
    rcases hi with a|b
    · exact simple_pent_from_cycles G r (R.boundary_adjacency G) (R.boundary_nonbacktracking G) i a
    · exact hex_nodup_from_girth_five G r (R.boundary_adjacency G)
        (R.boundary_nonbacktracking G) girth i b
  have proper := ChartGates.actual_short_pairs_proper G r (R.boundary_adjacency G) cube
    (R.two_boundary_occurrences G) (R.boundary_nonbacktracking G)
    (fun i=>le_trans (by decide) (lower i)) simple girth no8
  obtain ⟨u,c,is,L⟩ := ChartGates.dyadic_of_girth_five_proper_short_lists G r
    (R.boundary_adjacency G) cube (R.two_boundary_occurrences G)
    (R.boundary_nonbacktracking G) lower simple proper large
  refine ⟨u,c,is,L.resolve_left ?_⟩
  have h := girth _ _ is
  omega

#print axioms girth_five_of_labelled_cycles
end EGRotation


namespace EGRotation
open EGCellCounts
variable {V : Type*} [BEq V] [LawfulBEq V] (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

noncomputable def signedPentagonCount (R : Rotation G) (tw : G.edgeSet→Bool) : Nat := by
  letI : DecidableEq V := Classical.decEq V
  let S := {x : Flag G // traverse G R tw x}
  letI : Fintype S := Fintype.ofFinite S
  letI : DecidableEq S := Classical.decEq S
  let Q : Labelled.Data G (S:=S) := signedData G R tw
  exact (Finset.univ.filter (fun i=>(Q.boundaries G i).length=5)).card

set_option maxHeartbeats 3000000 in
theorem girth_five_of_signed_cubic_rotation (R : Rotation G) (tw : G.edgeSet→Bool)
    (cube : ∀ v, G.degree v=3)
    (girth : ∀ u (w : G.Walk u u), w.IsCycle → 5≤w.length)
    (large : 56*max 0 (-signedQuantitativeEuler G R tw) +
      14*(signedPentagonCount G R tw : Int) < (Fintype.card V : Int)) :
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ (c.length=8 ∨ c.length=16) := by
  letI : DecidableEq V := Classical.decEq V
  let S := {x : Flag G // traverse G R tw x}
  letI : Fintype S := Fintype.ofFinite S
  letI : DecidableEq S := Classical.decEq S
  let Q : Labelled.Data G (S:=S) := signedData G R tw
  exact girth_five_of_labelled_cycles G Q cube girth large

#print axioms girth_five_of_signed_cubic_rotation
end EGRotation
