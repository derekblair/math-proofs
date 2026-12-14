
namespace SparseHexC8
set_option maxRecDepth 50000 in
set_option maxHeartbeats 1000000 in
theorem separated_heptagon_triple :
    ∀ s : Finset (Fin 7), s.card=3 → (∀ j : Fin 7, j∈s→j+1∉s) →
      ∃ j : Fin 7, s={j,j+2,j+4} := by
  decide

#print axioms separated_heptagon_triple
end SparseHexC8

namespace SparseHexC8
theorem thirty_from_local {I : Type*} [Fintype I]
    (len k : I→Nat) (n chi : Int)
    (euler : 2*(Fintype.card I : Int)=n+2*chi)
    (incidence : (∑ i,(len i : Int))=3*n)
    (lower : ∀ i,5≤len i)
    (selected : (∑ i,(k i : Int))=5*((Finset.univ.filter (fun i=>len i=5)).card : Int))
    (atPent : ∀ i,len i=5→k i=0)
    (atOther : ∀ i,len i≠5→2*k i+len i%2≤len i)
    (atSeven : ∀ i,len i=7→k i≤2) (noEight : ∀ i,len i≠8) :
    n≤6*((Finset.univ.filter (fun i=>len i=6)).card : Int)-30*chi := by
  classical
  let p (i : I) : Int := if len i=5 then 1 else 0
  let h (i : I) : Int := if len i=6 then 1 else 0
  let l (i : I) : Int := if len i=5 ∨ len i=6 then 0 else 1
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
  have row (i : I) : (k i : Int)+5*p i+3*h i+5*l i≤len i := by
    have li := lower i
    by_cases p5 : len i=5
    · have q := atPent i p5
      simp [p,h,l,p5,q]
    have q := atOther i p5
    by_cases p6 : len i=6
    · simp [p,h,l,p5,p6]
      omega
    by_cases p7 : len i=7
    · have j := atSeven i p7
      simp [p,h,l,p5,p6,p7]
      omega
    have p8 := noEight i
    simp [p,h,l,p5,p6]
    omega
  have per₁ (i : I) : (6 : Int)+l i≤len i+p i := by
    have q := lower i
    by_cases p5 : len i=5 <;> by_cases p6 : len i=6 <;> simp [l,p,p5,p6] <;> omega
  have t := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => row i)
  have e₁ := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => per₁ i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul,Finset.card_univ] at t e₁
  rw [← pcard] at selected
  omega

#print axioms thirty_from_local
end SparseHexC8


namespace SparseHexC8
open scoped BigOperators
variable {I : Type*} [Fintype I]

theorem paired_thirty_length_budget (len : I→Nat)
    (turn : ∀ i, Equiv.Perm (Fin (len i)))
    (m : (Σ i,Fin (len i))→(Σ i,Fin (len i)))
    (hm : Function.Involutive m)
    (n chi : Int)
    (euler : 2*(Fintype.card I : Int)=n+2*chi)
    (incidence : (∑ i,(len i : Int))=3*n)
    (lo : ∀ i,5≤len i)
    (notPent : ∀ s,len s.1=5→ len (m s).1≠5)
    (noConsecutive : ∀ i, len i≠5 → ∀ k : Fin (len i),
      len (m ⟨i,k⟩).1=5→len (m ⟨i,turn i k⟩).1≠5)
    (atSeven : ∀ i,len i=7 →
      (Finset.univ.filter (fun k : Fin (len i)=>len (m ⟨i,k⟩).1=5)).card≤2)
    (noEight : ∀ i,len i≠8) :
    n≤6*((Finset.univ.filter (fun i=>len i=6)).card : Int)-30*chi := by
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
  apply thirty_from_local len (fun i=>(K i).card) n chi euler incidence lo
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
  · exact atSeven
  · exact noEight

#print axioms paired_thirty_length_budget
end SparseHexC8


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem hept_step_cast (r : I→List V) (i : I) (len : (r i).length=7) (j : Fin 7) :
    step r ⟨i,Fin.cast len.symm j⟩=⟨i,Fin.cast len.symm (j+1)⟩ := by
  refine slot_val_ext (step r ⟨i,Fin.cast len.symm j⟩) ⟨i,Fin.cast len.symm (j+1)⟩ rfl ?_
  change (cyclicStep (Fin.cast len.symm j)).val=(j+1).val
  rw [cyclicStep_mod]
  change (j.val+1)%(r i).length=(j+1).val
  rw [len] <;> rfl

theorem hept_cap_two [Fintype I] (G : SimpleGraph V) (r : I→List V)
    (m : Slot r→Slot r)
    (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (physical : ∀ s,samePhysicalSide r s (m s))
    (simple : ∀ i,(r i).length=5→(r i).Nodup)
    (pdisj : ∀ i j,i≠j→(r i).length=5→(r j).length=5→∀ v,v∈r i→v∈r j→False)
    (proper : ∀ i j,(r i).length=5→(r j).length=7→ProperFaces (r i) (r j))
    (indep : ∀ s,(r s.1).length≠5→(r (m s).1).length=5→(r (m (step r s)).1).length≠5)
    (no16 : ∀ u (w : G.Walk u u),w.IsCycle→w.length≠16)
    (i : I) (len : (r i).length=7) (hn : (r i).Nodup) :
    (Finset.univ.filter (fun k : Fin (r i).length=>(r (m ⟨i,k⟩).1).length=5)).card≤2 := by
  classical
  let f (j : Fin 7) := (r (m ⟨i,Fin.cast len.symm j⟩).1).length=5
  let K : Finset (Fin 7) := Finset.univ.filter f
  have hK : ∀ j, j∈K ↔ f j := by simp [K]
  have nc : ∀ j : Fin 7,j∈K→j+1∉K := by
    intro j hj hnext
    apply indep ⟨i,Fin.cast len.symm j⟩ (by simp [len]) ((hK _).mp hj)
    rw [hept_step_cast r i len]
    exact (hK _).mp hnext
  have val (j : Fin 7) : cyclicRotate 7 j=j+1 := by
    apply Fin.ext
    exact cyclicStep_mod j
  have cap := SparseHexC8.independent_successor_count (cyclicRotate 7) K
    (fun j hj=>by simpa only [val] using nc j hj)
  have e : {j : Fin (r i).length // (r (m ⟨i,j⟩).1).length=5} ≃ {j : Fin 7 // f j} := {
    toFun := fun j=>⟨Fin.cast len j,by simpa [f] using j.property⟩
    invFun := fun j=>⟨Fin.cast len.symm j,j.property⟩
    left_inv := by intro j; apply Subtype.ext; simp
    right_inv := by intro j; apply Subtype.ext; simp }
  have hc :
      (Finset.univ.filter (fun k : Fin (r i).length=>(r (m ⟨i,k⟩).1).length=5)).card = K.card := by
    simpa only [Fintype.card_subtype,K] using Fintype.card_congr e
  rw [hc]
  by_contra hur
  have three : K.card=3 := by
    have one : Fintype.card (Fin 7)=7 := Fintype.card_fin 7
    rw [one] at cap
    omega
  obtain ⟨j,hj⟩ := SparseHexC8.separated_heptagon_triple K three nc
  have p₀ : f j := (hK j).mp (by rw [hj]; simp)
  have p₂ : f (j+2) := (hK _).mp (by rw [hj]; simp)
  have p₄ : f (j+4) := (hK _).mp (by rw [hj]; simp)
  obtain ⟨u,w,h,l⟩ := three_heptagon_mates_give_C16 G r m adj physical simple pdisj proper i len hn
    j p₀ p₂ p₄
  exact no16 u w h l

#print axioms hept_cap_two
end ChartGates


namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem no8_no16_signed_side_pressure [Fintype V] [Fintype I]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : I→List V)
    (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (cube : ∀ v,G.degree v=3)
    (two : letI := Classical.decEq V; ∀ e : G.edgeSet,
      Fintype.card {s : Slot r // slotEdge G r adj s=e}=2)
    (nb : ∀ x,vertex r ((step r).symm x) ≠ vertex r (step r x))
    (lower : ∀ i,5 ≤ (r i).length)
    (simple : ∀ i,(r i).length=5∨(r i).length=6 → (r i).Nodup)
    (girth : ∀ u (c : G.Walk u u), c.IsCycle → 5≤c.length)
    (no8 : ∀ u (c : G.Walk u u), c.IsCycle → c.length≠8)
    (no16 : ∀ u (c : G.Walk u u), c.IsCycle → c.length≠16) :
    (Fintype.card V : Int)≤6*((Finset.univ.filter (fun i=>(r i).length=6)).card : Int)
      -30*eulerCharacteristic G r := by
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
  have p57 (i j : I) (lp : (r i).length=5) (lh : (r j).length=7) :
      ProperFaces (r i) (r j) := by
    have nj : i≠j := by
      intro e
      rw [e] at lp
      omega
    have wd := disk_wedges_from_two_edge_sides G r adj cube two nb lo₂ [i,j] (by simp [nj])
    have ar : ∀ p∈[r i,r j],∀ a b,(a,b)∈rawPairs p→G.Adj a b := by
      intro p h a b hab
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact adj i a b hab
      · exact adj j a b hab
    refine (pent_hept_proper_or_short G (degree_three_chart G cube) (r i) (r j)
      lp lh (simple i (.inl lp)) (hept_nodup_from_girth G r adj nb girth j lh) wd ar).resolve_right ?_
    rintro ⟨u,c,hc,l|l|l⟩
    · have e := girth u c hc; omega
    · have e := girth u c hc; omega
    · exact no8 u c hc l
  have oct (i : I) : (r i).length≠8 := by
    intro h
    obtain ⟨u,c,hc,lc⟩ := raw_ring_to_actual_cycle G (r i) (by omega)
      (oct_nodup_from_girth G r adj nb girth i h) (adj i)
    exact no8 u c hc (lc.trans h)
  have consecutive := pent_mates_not_consecutive r m (fun s=>(hp s).2) nb lo₂
    (fun i h=>simple i (.inl h)) pent_disj wedge
  obtain ⟨incc,eu⟩ := cubic_identities G r adj two cube
  apply SparseHexC8.paired_thirty_length_budget (fun i=>(r i).length)
    (fun i=>cyclicRotate (r i).length) m mi _ _ eu incc lower
  · exact pent_mate_nonpent r m (fun s=>(hp s).2) (fun s=>(hp s).1)
      (fun i h=>simple i (.inl h)) pent_disj
  · intro i li k p
    exact consecutive ⟨i,k⟩ li p
  · intro i hi
    exact hept_cap_two G r m adj (fun s=>(hp s).2) (fun j h=>simple j (.inl h))
      pent_disj p57 consecutive no16 i hi (hept_nodup_from_girth G r adj nb girth i hi)
  · exact oct

#print axioms no8_no16_signed_side_pressure
end ChartGates


namespace EGRotation
open EGCellCounts
variable {V : Type*} [Fintype V] [BEq V] [LawfulBEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem signed_no8_no16_vertex_bound (R : Rotation G) (tw : G.edgeSet→Bool)
    (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (no8 : ∀ u (w : G.Walk u u),w.IsCycle→w.length≠8)
    (no16 : ∀ u (w : G.Walk u u),w.IsCycle→w.length≠16) :
    (Fintype.card V : Int)≤6*(ChartGates.c6Census G : Int)-30*signedQuantitativeEuler G R tw := by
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
  have e := ChartGates.no8_no16_signed_side_pressure G r (Q.boundary_adjacency G) cube
    (Q.two_boundary_occurrences G) (Q.boundary_nonbacktracking G) lower simple girth no8 no16
  have h := ChartGates.faceHex_count_le_census G r (Q.boundary_adjacency G)
    (fun i w=>simple i (.inr w)) (fun i j ne u v=>proper i j ne (.inr u) (.inr v))
  have hc : ((Finset.univ.filter (fun i=>(r i).length=6)).card : Int)≤ChartGates.c6Census G := by
    exact_mod_cast h
  change (Fintype.card V : Int)≤6*((Finset.univ.filter (fun i=>(r i).length=6)).card : Int)-
    30*signedQuantitativeEuler G R tw at e
  omega

theorem dyadic_of_sparse_hex_thirty_minSignedEulerGenus (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (large : 6*(ChartGates.c6Census G : Int) +
      30*((minSignedEulerGenus G cube : Int)-
          2*(Nat.card G.ConnectedComponent : Int)) < (Fintype.card V : Int)) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle∧(w.length=8∨w.length=16) := by
  by_contra ne
  obtain ⟨s,hs⟩ := minSignedEulerGenus_attained G cube
  have e := signed_no8_no16_vertex_bound G s.1 s.2 cube girth
    (fun u w h l=>ne ⟨u,w,h,.inl l⟩) (fun u w h l=>ne ⟨u,w,h,.inr l⟩)
  rw [←hs] at large
  change 6*(ChartGates.c6Census G : Int) +
    30*(((Int.toNat (2*(Nat.card G.ConnectedComponent : Int)-
      signedQuantitativeEuler G s.1 s.2)) : Int) -
      2*(Nat.card G.ConnectedComponent : Int)) < (Fintype.card V : Int) at large
  omega

theorem dyadic_of_C6_free_thirty_minSignedEulerGenus (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (no6 : ∀ u (w : G.Walk u u),w.IsCycle→w.length≠6)
    (large : 30*((minSignedEulerGenus G cube : Int)-
          2*(Nat.card G.ConnectedComponent : Int)) < (Fintype.card V : Int)) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle∧(w.length=8∨w.length=16) := by
  apply dyadic_of_sparse_hex_thirty_minSignedEulerGenus G cube girth
  simpa [ChartGates.c6Census_zero_of_no6 G no6] using large

#print axioms dyadic_of_sparse_hex_thirty_minSignedEulerGenus
#print axioms dyadic_of_C6_free_thirty_minSignedEulerGenus
end EGRotation
