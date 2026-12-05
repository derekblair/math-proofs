
open scoped BigOperators
namespace SparseHexC8

theorem independent_successor_count {S : Type*} [Fintype S]
    (turn : Equiv.Perm S) (A : Finset S)
    (independent : ∀ s∈A,turn s∉A) :
    2*A.card+Fintype.card S%2≤Fintype.card S := by
  classical
  let B := A.map turn.toEmbedding
  have nd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact independent z hz hx
  have hc : (A∪B).card≤Fintype.card S := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint nd] at hc
  simp [B] at hc
  omega

theorem fifty_bound (n chi faces h p l o : Int)
    (euler : 2*faces=n+2*chi)
    (classify : faces=h+p+l)
    (evenBudget : 15*p+o≤3*n)
    (minLength : 6*faces+l≤3*n+p)
    (parityLength : 6*faces+2*l≤3*n+p+o) :
    n≤8*h-50*chi := by omega

theorem packing_bound (n chi faces h p l : Int)
    (euler : 2*faces=n+2*chi) (classify : faces=h+p+l)
    (minLength : 6*faces+l≤3*n+p) :
    n≤2*h+4*p-14*chi := by omega

theorem budget_from_local {I : Type*} [Fintype I]
    (len k : I→Nat) (n chi : Int)
    (euler : 2*(Fintype.card I : Int)=n+2*chi)
    (incidence : (∑ i,(len i : Int))=3*n)
    (lower : ∀ i,5≤len i)
    (selected : (∑ i,(k i : Int))=5*((Finset.univ.filter (fun i=>len i=5)).card : Int))
    (atPent : ∀ i,len i=5→k i=0)
    (atOther : ∀ i,len i≠5→2*k i+len i%2≤len i) :
    n≤8*((Finset.univ.filter (fun i=>len i=6)).card : Int)-50*chi := by
  classical
  let p (i : I) : Int := if len i=5 then 1 else 0
  let h (i : I) : Int := if len i=6 then 1 else 0
  let l (i : I) : Int := if len i=5 ∨ len i=6 then 0 else 1
  let o (i : I) : Int := if len i=5 then 0 else (len i%2 : Nat)
  have pcard : (∑ i,p i)=((Finset.univ.filter (fun i=>len i=5)).card : Int) := by
    simp [p,Finset.sum_ite]
  have hcard : (∑ i,h i)=((Finset.univ.filter (fun i=>len i=6)).card : Int) := by
    simp [h,Finset.sum_ite]
  have cls : (Fintype.card I : Int) = (∑ i,h i)+(∑ i,p i)+(∑ i,l i) := by
    rw [← Finset.sum_add_distrib,←Finset.sum_add_distrib]
    trans ∑ i : I,(1 : Int)
    · simp
    · apply Finset.sum_congr rfl
      intro i _
      by_cases p5 : len i=5 <;> by_cases p6 : len i=6 <;> simp_all [p,h,l]
  have row (i : I) : 2*(k i : Int)+o i+5*p i≤len i := by
    by_cases h : len i=5
    · simp [p,o,h,atPent i h]
    · have q := atOther i h
      simp [p,o,h]
      exact_mod_cast q
  have per₁ (i : I) : (6 : Int)+l i≤len i+p i := by
    have q := lower i
    by_cases p5 : len i=5 <;> by_cases p6 : len i=6 <;> simp [l,p,p5,p6] <;> omega
  have per₂ (i : I) : (6 : Int)+2*l i≤len i+p i+o i := by
    have q := lower i
    by_cases p5 : len i=5 <;> by_cases p6 : len i=6 <;> simp [l,p,o,p5,p6] <;> omega
  have t := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => row i)
  have e₁ := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => per₁ i)
  have e₂ := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => per₂ i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ] at t e₁ e₂
  have z := fifty_bound n chi (Fintype.card I : Int) (∑ i,h i)
    (∑ i,p i) (∑ i,l i) (∑ i,o i) euler cls
    (by omega) (by omega) (by omega)
  simpa only [hcard] using z
#print axioms independent_successor_count
#print axioms fifty_bound
#print axioms budget_from_local
end SparseHexC8

namespace SparseHexC8
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem paired_local_length_budget (len : I→Nat)
    (turn : ∀ i, Equiv.Perm (Fin (len i)))
    (m : (Σ i,Fin (len i))→(Σ i,Fin (len i)))
    (hm : Function.Involutive m)
    (n chi : Int)
    (euler : 2*(Fintype.card I : Int)=n+2*chi)
    (incidence : (∑ i,(len i : Int))=3*n)
    (lo : ∀ i,5≤len i)
    (notPent : ∀ s,len s.1=5→ len (m s).1≠5)
    (noConsecutive : ∀ i, len i≠5 → ∀ k : Fin (len i),
      len (m ⟨i,k⟩).1=5→len (m ⟨i,turn i k⟩).1≠5) :
    n≤8*((Finset.univ.filter (fun i=>len i=6)).card : Int)-50*chi := by
  classical
  let P (s : Σ i,Fin (len i)) : Prop := len (m s).1=5
  let K (i : I) : Finset (Fin (len i)) := Finset.univ.filter (fun x=>P ⟨i,x⟩)
  have sumK : (∑ i,(K i).card) =
      ((Finset.univ : Finset (Σ i,Fin (len i))).filter P).card := by
    let e : {s : Σ i,Fin (len i) // P s} ≃
        Σ i, {x : Fin (len i) // P ⟨i,x⟩} := {
      toFun := fun s=>⟨s.val.1,⟨s.val.2,s.property⟩⟩
      invFun := fun x=>⟨⟨x.1,x.2.val⟩,x.2.property⟩
      left_inv := by rintro ⟨⟨i,k⟩,h⟩; rfl
      right_inv := by rintro ⟨i,⟨k,h⟩⟩; rfl }
    have eq := Fintype.card_congr e
    rw [Fintype.card_sigma,Fintype.card_subtype] at eq
    simpa only [Fintype.card_subtype,K] using eq.symm
  have sumM : ((Finset.univ : Finset (Σ i,Fin (len i))).filter P).card =
      ((Finset.univ : Finset (Σ i,Fin (len i))).filter (fun s=>len s.1=5)).card := by
    let e : {s : Σ i,Fin (len i) // P s} ≃ {s : Σ i,Fin (len i) // len s.1=5} := {
      toFun := fun s=>⟨m s.val,s.property⟩
      invFun := fun s=>⟨m s.val,by show len (m (m s.val)).1=5; rw [hm]; exact s.property⟩
      left_inv := by intro x; exact Subtype.ext (hm x.val)
      right_inv := by intro x; exact Subtype.ext (hm x.val) }
    simpa only [Fintype.card_subtype] using Fintype.card_congr e
  have cnt : (∑ i,(K i).card) =
      5*(Finset.univ.filter (fun i=>len i=5)).card := by
    rw [sumK,sumM,PentagonSideBudget.selected_slot_card len (fun i=>len i=5)]
    rw [Finset.sum_const_nat (m:=5)]
    · omega
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
  apply budget_from_local len (fun i=>(K i).card) n chi euler incidence lo
  · exact_mod_cast cnt
  · intro i li
    have h K₁ : K₁∈K i → False := by
      intro hm
      exact notPent ⟨i,K₁⟩ li ((Finset.mem_filter.mp hm).2)
    have Z : K i=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact h
    simp [Z]
  · intro i li
    have h := independent_successor_count (turn i) (K i) (by
      intro x hx hy
      exact noConsecutive i li x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    simpa using h

#print axioms paired_local_length_budget
end SparseHexC8


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem pent_wedge_of_two_edges (r : List V) (lr : r.length=5) (nr : r.Nodup)
    (a v b : V) (ne : a≠b) (e₁ : Touch r a v) (e₂ : Touch r v b) :
    ∃ w∈rawWedges r,WedgeConflict ((v,a),b) w := by
  obtain ⟨x,y,z,orient⟩ := orient_five_edge r lr a v e₁
  have ev := (orient.touch_iff v b).mpr e₂
  have bz : b=z := by
    change ((v,b)∈rawPairs [a,x,y,z,v] ∨ (b,v)∈rawPairs [a,x,y,z,v]) at ev
    have nn := orient.vertices.nodup_iff.mpr nr
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nn
    simp [rawPairs] at ev
    grind

  subst b
  have w : ((v,z),a)∈rawWedges [a,x,y,z,v] := by
    simp [rawWedges]
  obtain ⟨w,hw,hc⟩ := orient.wedge_original _ w
  exact ⟨w,hw,(show WedgeConflict ((v,a),z) ((v,z),a) from
    ⟨rfl,.inr ⟨rfl,rfl⟩⟩).trans hc⟩

end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem pent_mates_not_consecutive (r : I→List V) (m : Slot r→Slot r)
    (physical : ∀ s,samePhysicalSide r s (m s))
    (nb : ∀ s,vertex r ((step r).symm s)≠vertex r (step r s))
    (lo : ∀ i,2≤(r i).length)
    (simple : ∀ i,(r i).length=5→(r i).Nodup)
    (pdisj : ∀ i j,i≠j→(r i).length=5→(r j).length=5→
      ∀ v,v∈r i→v∈r j→False)
    (noDupWedge : ∀ i j,i≠j→∀ a∈rawWedges (r i),∀ b∈rawWedges (r j),¬WedgeConflict a b)
    (s : Slot r) (nonpent : (r s.1).length≠5)
    (pent : (r (m s).1).length=5) :
    (r (m (step r s)).1).length≠5 := by
  intro nextPent
  let t := step r s
  let a := vertex r s
  let v := vertex r t
  let b := vertex r (step r t)
  have sides (z : Slot r) :
      sidePair r z=some (vertex r z,vertex r (step r z)) :=
    (slotPair_optional r z).trans (congrArg some (slotPair_vertices r z))
  have e₁ : Touch (r (m s).1) a v := physical_mate_touch r (.inl (sides s)) (physical s)
  have e₂ : Touch (r (m t).1) v b := physical_mate_touch r (.inl (sides t)) (physical t)
  let j := (m s).1
  let k := (m t).1
  have eq : j=k := by
    by_contra ne
    exact pdisj j k ne pent nextPent v (touch_mem _ _ _ e₁).2 (touch_mem _ _ _ e₂).1
  have ne : a≠b := by simpa only [t,a,b,Equiv.symm_apply_apply] using nb t
  have e₂' : Touch (r j) v b := eq.symm ▸ e₂
  obtain ⟨w,hwm,hc⟩ := pent_wedge_of_two_edges (r j) pent (simple j pent) a v b ne e₁ e₂'
  have ht : t∈slotsOf r s.1 := by
    exact List.mem_map.mpr ⟨s.2,List.mem_finRange _,rfl⟩
  have hw : wedgeAt r t∈rawWedges (r s.1) := by
    rw [rawWedges_at r s.1 (lo s.1)]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have we : wedgeAt r t=((v,a),b) := by simp [wedgeAt,t,v,a,b]
  rw [we] at hw
  exact noDupWedge s.1 j (fun e=>nonpent (e.symm ▸ pent)) _ hw _ hwm hc

#print axioms pent_mates_not_consecutive
end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem pent_mate_nonpent (r : I→List V) (m : Slot r→Slot r)
    (physical : ∀ s,samePhysicalSide r s (m s))
    (distinct : ∀ s,m s≠s)
    (simple : ∀ i,(r i).length=5→(r i).Nodup)
    (pdisj : ∀ i j,i≠j→(r i).length=5→(r j).length=5→
      ∀ v,v∈r i→v∈r j→False)
    (s : Slot r) (h : (r s.1).length=5) : (r (m s).1).length≠5 := by
  intro hp
  have ne : s.1≠(m s).1 := fun e=>
    distinct s (one_pent_occurrence r h (simple _ h) e.symm (physical s))
  obtain ⟨a,b,ha,hb⟩ := physical s
  apply pdisj s.1 (m s).1 ne h hp a
  · exact (touch_mem _ _ _ (.inl (List.mem_of_getElem? ha))).1
  · exact (touch_mem _ _ _ (physical_mate_touch r (.inl ha) (physical s))).1

theorem no8_signed_side_pressure [Fintype V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : I→List V)
    (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (cube : ∀ v,G.degree v=3)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s=e}=2)
    (nb : ∀ x,vertex r ((step r).symm x) ≠ vertex r (step r x))
    (lower : ∀ i,5 ≤ (r i).length)
    (simple : ∀ i,(r i).length=5∨(r i).length=6 → (r i).Nodup)
    (girth : ∀ u (c : G.Walk u u), c.IsCycle → 5≤c.length)
    (no8 : ∀ u (c : G.Walk u u), c.IsCycle → c.length≠8) :
    (Fintype.card V : Int)≤8*((Finset.univ.filter (fun i=>(r i).length=6)).card : Int)
      -50*eulerCharacteristic G r := by
  classical
  have lo₂ (i) : 2≤(r i).length := le_trans (by decide) (lower i)
  have proper := actual_short_pairs_proper G r adj cube two nb lo₂ simple girth no8
  have pent_disj (i j : I) (ne : i≠j) (li : (r i).length=5) (lj : (r j).length=5) :=
    no8_pentagons_vertex_disjoint G (degree_three_chart G cube) r adj nb no8
      i j ne li lj (simple i (.inl li)) (simple j (.inl lj)) (proper i j ne (.inl li) (.inl lj))
  have once : ∀ s,∃ t,(t≠s ∧ samePhysicalSide r s t) ∧
      ∀ q,(q≠s ∧ samePhysicalSide r s q)→q=t := by
    intro s
    obtain ⟨t,⟨hne,he⟩,uniq⟩ := other_of_two (slotEdge G r adj) two s
    exact ⟨t,⟨hne,(physical_iff_slotEdge G r adj s t).mpr he⟩,
      fun q hq=>uniq q ⟨hq.1,(physical_iff_slotEdge G r adj s q).mp hq.2⟩⟩
  obtain ⟨m,mi,hp⟩ := HexDensity.involution_of_two_sides (samePhysicalSide r)
    (physicalSide_symm r) once
  have wedge : ∀ i j,i≠j→∀ a∈rawWedges (r i),∀ b∈rawWedges (r j),¬WedgeConflict a b := by
    intro i j ne
    have t := disk_wedges_from_two_edge_sides G r adj cube two nb lo₂ [i,j] (by simp [ne])
    simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil] at t
    exact (List.pairwise_append.mp t).2.2
  obtain ⟨incc,eu⟩ := cubic_identities G r adj two cube
  apply SparseHexC8.paired_local_length_budget (fun i=>(r i).length)
    (fun i=>cyclicRotate (r i).length) m mi _ _ eu incc lower
  · exact pent_mate_nonpent r m (fun s=>(hp s).2) (fun s=>(hp s).1)
      (fun i h=>simple i (.inl h)) pent_disj
  · intro i li k p
    exact pent_mates_not_consecutive r m (fun s=>(hp s).2) nb lo₂
      (fun i h=>simple i (.inl h)) pent_disj wedge ⟨i,k⟩ li p

#print axioms no8_signed_side_pressure
end ChartGates


namespace EGRotation
open EGCellCounts
variable {V : Type*} [Fintype V] [BEq V] [LawfulBEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signed_no8_vertex_bound (R : Rotation G) (tw : G.edgeSet→Bool)
    (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (no8 : ∀ u (w : G.Walk u u),w.IsCycle→w.length≠8) :
    (Fintype.card V : Int)≤8*(ChartGates.c6Census G : Int)-50*signedQuantitativeEuler G R tw := by
  letI : DecidableEq V := Classical.decEq V
  let S := {x : Flag G // traverse G R tw x}
  letI : Fintype S := Fintype.ofFinite S
  letI : DecidableEq S := Classical.decEq S
  let Q : Labelled.Data G (S:=S) := signedData G R tw
  let r := Q.boundaries G
  have lower (i : Face Q.next) : 5 ≤ (r i).length := by
    by_contra! h
    have hr : (r i).length=size Q.next i := rings_length _ _ _
    have hm : root Q.next i ∈ Q.next.support :=
      Equiv.Perm.mem_support.mpr (Q.fixedFree _)
    have hc : root Q.next i ∈ (Q.next.cycleOf (root Q.next i)).support :=
      Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl,hm⟩
    have pos : 0 < (r i).length := hr.symm ▸ Finset.card_pos.mpr ⟨_,hc⟩
    exact small_boundary_lt_five_impossible G r (Q.boundary_adjacency G)
      (Q.boundary_nonbacktracking G) girth i pos (by omega)
  have simple (i : Face Q.next) (hi : (r i).length=5∨(r i).length=6) : (r i).Nodup := by
    rcases hi with a|b
    · exact simple_pent_from_cycles G r (Q.boundary_adjacency G) (Q.boundary_nonbacktracking G) i a
    · exact hex_nodup_from_girth_five G r (Q.boundary_adjacency G)
        (Q.boundary_nonbacktracking G) girth i b
  have proper := ChartGates.actual_short_pairs_proper G r (Q.boundary_adjacency G) cube
    (Q.two_boundary_occurrences G) (Q.boundary_nonbacktracking G)
    (fun i=>le_trans (by decide) (lower i)) simple girth no8
  have e := ChartGates.no8_signed_side_pressure G r (Q.boundary_adjacency G) cube
    (Q.two_boundary_occurrences G) (Q.boundary_nonbacktracking G) lower simple girth no8
  have h := ChartGates.faceHex_count_le_census G r (Q.boundary_adjacency G)
    (fun i w=>simple i (.inr w)) (fun i j ne u v=>proper i j ne (.inr u) (.inr v))
  have hc : ((Finset.univ.filter (fun i=>(r i).length=6)).card : Int)≤ChartGates.c6Census G := by
    exact_mod_cast h
  change (Fintype.card V : Int)≤8*((Finset.univ.filter (fun i=>(r i).length=6)).card : Int)-
    50*signedQuantitativeEuler G R tw at e
  omega

theorem C8_of_sparse_hex_minSignedEulerGenus (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (large : 8*(ChartGates.c6Census G : Int) +
      50*((minSignedEulerGenus G cube : Int)-
          2*(Nat.card G.ConnectedComponent : Int)) < (Fintype.card V : Int)) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle∧w.length=8 := by
  by_contra ne
  obtain ⟨s,hs⟩ := minSignedEulerGenus_attained G cube
  have e := signed_no8_vertex_bound G s.1 s.2 cube girth
    (fun u w h l=>ne ⟨u,w,h,l⟩)
  rw [←hs] at large
  change 8*(ChartGates.c6Census G : Int) +
    50*(((Int.toNat (2*(Nat.card G.ConnectedComponent : Int)-
      signedQuantitativeEuler G s.1 s.2)) : Int) -
      2*(Nat.card G.ConnectedComponent : Int)) < (Fintype.card V : Int) at large
  omega

#print axioms C8_of_sparse_hex_minSignedEulerGenus
end EGRotation


namespace ChartGates
open OppositeHexAtlas
universe u
variable {V : Type u} [BEq V] [LawfulBEq V]

theorem raw_ring_to_actual_cycle (G : SimpleGraph V) (r : List V) (lower : 3≤r.length)
    (simple : r.Nodup) (ar : ∀ a b,(a,b)∈rawPairs r→G.Adj a b) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle∧w.length=r.length := by
  let n := r.length
  let p := List.range n
  have plen : p.length=n := List.length_range
  let a := r.get ⟨0,by omega⟩
  let f : Nat→V := fun k=>r.getD k a
  have hF : p.map f=r := by
    apply List.ext_getElem
    · simp [p,n]
    · intro k hk hk'
      simp only [p,f,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk',Option.getD_some]
  have hed := loose_edges_preserved [p] f G.Adj (fun _ _ h=>G.symm h) (by
    intro l hl a b hb
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hl
    rw [hl,hF] at hb
    exact ar a b hb)
  have hinj (x y : Nat) (hx : ∃ j,ed x j∈es [p]) (hy : ∃ j,ed y j∈es [p]) :
      f x=f y→x=y := by
    obtain ⟨j,hm⟩ := hx
    obtain ⟨k,hn⟩ := hy
    have hx' : x<n := by simpa [p] using edge_left_mem_flat [p] x j hm
    have hy' : y<n := by simpa [p] using edge_left_mem_flat [p] y k hn
    exact getD_inj_bounded r a simple x y hx' hy'
  obtain ⟨u,w,hw,hwl⟩ := short_literal_to_walk G [p] p
    (by rwa [plen]) List.nodup_range
    (fun e he=>(chart_edge_mem [p] e).mpr ⟨p,by simp,he⟩) f (fun a ha b hb => hinj a b ha hb) hed
  exact ⟨u,w,hw,hwl.trans plen⟩

theorem c6Census_zero_of_no6 [Fintype V] (G : SimpleGraph V)
    (no6 : ∀ u (w : G.Walk u u),w.IsCycle→w.length≠6) :
    c6Census G=0 := by
  classical
  unfold c6Census
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨p,hlen,simple,_,ar⟩ := (Finset.mem_filter.mp hs).2
  obtain ⟨u,w,h,l⟩ := raw_ring_to_actual_cycle G p (by omega) simple ar
  exact no6 u w h (l.trans hlen)
#print axioms c6Census_zero_of_no6
end ChartGates

namespace EGRotation
variable {V : Type*} [Fintype V] [BEq V] [LawfulBEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem C8_of_C6_free_minSignedEulerGenus (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (no6 : ∀ u (w : G.Walk u u),w.IsCycle→w.length≠6)
    (large : 50*((minSignedEulerGenus G cube : Int)-
          2*(Nat.card G.ConnectedComponent : Int)) < (Fintype.card V : Int)) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle∧w.length=8 := by
  apply C8_of_sparse_hex_minSignedEulerGenus G cube girth
  simpa [ChartGates.c6Census_zero_of_no6 G no6] using large
#print axioms C8_of_C6_free_minSignedEulerGenus
end EGRotation
