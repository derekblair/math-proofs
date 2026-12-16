
namespace SignedEulerOptimization
variable {X : Type*} [Finite X]

noncomputable def candidates (f : X→Nat) : Finset Nat := by
  classical
  letI := Fintype.ofFinite X
  exact Finset.univ.image f

theorem mem_candidates (f : X→Nat) (k : Nat) :
    k∈candidates f ↔ ∃ x, f x=k := by
  classical
  letI := Fintype.ofFinite X
  unfold candidates
  simp only [Finset.mem_image,Finset.mem_univ,true_and]

theorem candidates_nonempty [Nonempty X] (f : X→Nat) : (candidates f).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨f x,(mem_candidates f _).mpr ⟨x,rfl⟩⟩

noncomputable def minimum [Nonempty X] (f : X→Nat) : Nat :=
  (candidates f).min' (candidates_nonempty f)

theorem minimum_le [Nonempty X] (f : X→Nat) (x : X) : minimum f≤f x := by
  unfold minimum
  exact Finset.min'_le _ _ ((mem_candidates f _).mpr ⟨x,rfl⟩)

theorem minimum_attained [Nonempty X] (f : X→Nat) : ∃ x, f x=minimum f := by
  exact (mem_candidates f _).mp (Finset.min'_mem _ (candidates_nonempty f))

theorem penalty_of_genus (c : Nat) (chi : Int) :
    max 0 (((Int.toNat (2*(c : Int)-chi)) : Int) - 2*(c : Int)) = max 0 (-chi) := by
  omega
#print axioms minimum_attained
#print axioms penalty_of_genus
end SignedEulerOptimization

namespace ChartGates
open EGCellCounts
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]

theorem neighbors_of_ring_position (G : SimpleGraph V) (r : I→List V)
    (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (nb : ∀ s, vertex r ((step r).symm s) ≠ vertex r (step r s))
    (i : I) (v : V) (h : v∈r i) :
    ∃ a b, a∈r i ∧ b∈r i ∧ a≠b ∧ G.Adj v a ∧ G.Adj v b := by
  obtain ⟨k,hk,he⟩ := List.getElem_of_mem h
  let q : Slot r := ⟨i,⟨k,hk⟩⟩
  have hv : vertex r q=v := he
  have ge (s : Slot r) : G.Adj (vertex r s) (vertex r (step r s)) := by
    apply adj s.1
    exact List.mem_of_getElem? ((slotPair_optional r s).trans
      (congrArg some (slotPair_vertices r s)))
  refine ⟨vertex r ((step r).symm q),vertex r (step r q),?_,?_,nb q,?_,?_⟩
  · apply List.get_mem
  · apply List.get_mem
  · simpa only [Equiv.apply_symm_apply,hv] using G.symm (ge ((step r).symm q))
  · simpa only [hv] using ge q

theorem no8_pentagons_vertex_disjoint (G : SimpleGraph V) (hd : DegreeAtMostThree G.Adj)
    (r : I→List V) (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (nb : ∀ s, vertex r ((step r).symm s) ≠ vertex r (step r s))
    (no8 : ∀ v (c : G.Walk v v), c.IsCycle→c.length≠8)
    (i j : I) (ne : i≠j) (li : (r i).length=5) (lj : (r j).length=5)
    (ni : (r i).Nodup) (nj : (r j).Nodup) (proper : ProperFaces (r i) (r j)) :
    ∀ v, v∈r i→v∈r j→False := by
  classical
  intro v hi hj
  obtain ⟨a,b,ha,hb,hab,va,vb⟩ := neighbors_of_ring_position G r adj nb i v hi
  obtain ⟨c,d,hc,he,hcd,vc,vd⟩ := neighbors_of_ring_position G r adj nb j v hj
  have shared (w : V) (hv : G.Adj v w) (a : w∈r i) (b : w∈r j) : False := by
    have ⟨er,es⟩ := (proper_character _ _ ni).mp proper |>.2 v w hv.ne hi hj a b
    obtain ⟨x,cy,sim,len⟩ := adjacent_pentagons_C8 G (r i) (r j) li lj ni nj proper
      v w er es (adj i) (adj j)
    exact no8 x cy sim len
  by_cases ac : a=c
  · exact shared a va ha (ac.symm ▸ hc)
  by_cases ad : a=d
  · exact shared a va ha (ad.symm ▸ he)
  by_cases bc : b=c
  · exact shared b vb hb (bc.symm ▸ hc)
  by_cases bd : b=d
  · exact shared b vb hb (bd.symm ▸ he)
  have hn : [a,b,c,d].Nodup := by simp [hab,ac,ad,bc,bd,hcd]
  have neighbors : ∀ x∈[a,b,c,d],G.Adj v x := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have g := hd v [a,b,c,d] hn neighbors
  simp at g

#print axioms no8_pentagons_vertex_disjoint
end ChartGates


namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]
variable [Fintype V]

/-- Vertex supports of unoriented simple C5s. In girth ≥5 no such ring
has a chord, so the support specifies the undirected cycle. -/
noncomputable def C5Support (G : SimpleGraph V) (S : Finset V) : Prop := by
  classical
  exact ∃ p : List V, p.length=5 ∧ p.Nodup ∧ p.toFinset=S ∧
    ∀ a b,(a,b)∈rawPairs p→G.Adj a b

def C5Pack (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ S∈P,C5Support G S) ∧
  ∀ S∈P,∀ T∈P,S≠T→Disjoint S T

noncomputable def c5Census (G : SimpleGraph V) : Nat := by
  classical
  exact (Finset.univ.filter (C5Support G)).card

noncomputable def c5Packing (G : SimpleGraph V) : Nat := by
  classical
  exact (Finset.univ.filter (C5Pack G)).sup Finset.card

theorem c5Packing_le_census (G : SimpleGraph V) :
    c5Packing G≤c5Census G := by
  classical
  unfold c5Packing c5Census
  apply Finset.sup_le
  intro P hP
  apply Finset.card_le_card
  intro s hs
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.1 s hs⟩

theorem facePent_count_le_pack [Fintype I] (G : SimpleGraph V) (r : I→List V)
    (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (simple : ∀ i,(r i).length=5→(r i).Nodup)
    (pair : ∀ i j,i≠j→(r i).length=5→(r j).length=5→
      ∀ v,v∈r i→v∈r j→False) :
    (Finset.univ.filter (fun i=>(r i).length=5)).card≤c5Packing G := by
  classical
  let F := Finset.univ.filter (fun i=>(r i).length=5)
  let f : I→Finset V := fun i=>(r i).toFinset
  have inj : Set.InjOn f (F : Set I) := by
    intro i hi j hj h
    by_contra ne
    have pi : (r i).length=5 := (Finset.mem_filter.mp hi).2
    have pj : (r j).length=5 := (Finset.mem_filter.mp hj).2
    let v := (r i).get ⟨0,by omega⟩
    have vi : v∈r i := List.get_mem (r i) ⟨0,by omega⟩
    have cc : v∈f i := List.mem_toFinset.mpr vi
    rw [h] at cc
    exact pair i j ne pi pj v vi (List.mem_toFinset.mp cc)
  let P := F.image f
  have hp : C5Pack G P := by
    constructor
    · intro s hs
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      have pi : (r i).length=5 := (Finset.mem_filter.mp hi).2
      exact ⟨r i,pi,simple i pi,rfl,adj i⟩
    · intro s hs t ht hst
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
      apply Finset.disjoint_left.mpr
      intro v vi vj
      exact pair i j (fun eq=>hst (congrArg f eq))
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        v (List.mem_toFinset.mp vi) (List.mem_toFinset.mp vj)
  have card : P.card=F.card := Finset.card_image_of_injOn inj
  rw [← card]
  unfold c5Packing
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩)

#print axioms facePent_count_le_pack
end ChartGates


namespace EGRotation
open EGCellCounts
variable {V : Type*} [Fintype V] [BEq V] [LawfulBEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev SignedEncoding := Rotation G × (G.edgeSet→Bool)

noncomputable def signed_component_cost (R : SignedEncoding G) : Nat :=
  Int.toNat (2*(Nat.card G.ConnectedComponent : Int) -
    signedQuantitativeEuler G R.1 R.2)

instance signedEncodingFinite : Finite (SignedEncoding G) := by
  classical
  letI : Finite (Rotation G) := Finite.of_injective
    (fun R : Rotation G => R.ports) (by
      rintro ⟨p,_,_⟩ ⟨q,_,_⟩ h
      change p=q at h
      cases h
      rfl)
  infer_instance

/-- Finite minimum of the combinatorial Euler costs over all port orders
and twists. No comparison with a topological optimum is asserted. -/
noncomputable def minSignedEulerGenus (cube : ∀ v,G.degree v=3) : Nat := by
  letI : Nonempty (SignedEncoding G) := ⟨fromCubic G cube,fun _=>false⟩
  exact SignedEulerOptimization.minimum (signed_component_cost G)

theorem minSignedEulerGenus_le (cube : ∀ v,G.degree v=3) (R : SignedEncoding G) :
    minSignedEulerGenus G cube≤signed_component_cost G R := by
  letI : Nonempty (SignedEncoding G) := ⟨fromCubic G cube,fun _=>false⟩
  exact SignedEulerOptimization.minimum_le (signed_component_cost G) R

theorem minSignedEulerGenus_attained (cube : ∀ v,G.degree v=3) :
    ∃ R : SignedEncoding G,signed_component_cost G R=minSignedEulerGenus G cube := by
  letI : Nonempty (SignedEncoding G) := ⟨fromCubic G cube,fun _=>false⟩
  exact SignedEulerOptimization.minimum_attained (signed_component_cost G)

theorem signed_pentagons_le_graph_packing (R : Rotation G) (tw : G.edgeSet→Bool)
    (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (no8 : ∀ u (w : G.Walk u u),w.IsCycle→w.length≠8) :
    signedPentagonCount G R tw≤ChartGates.c5Packing G := by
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
  apply ChartGates.facePent_count_le_pack G r (Q.boundary_adjacency G)
    (fun i h=>simple i (.inl h))
  intro i j ne li lj
  exact ChartGates.no8_pentagons_vertex_disjoint G (ChartGates.degree_three_chart G cube) r
    (Q.boundary_adjacency G) (Q.boundary_nonbacktracking G) no8
    i j ne li lj (simple i (.inl li)) (simple j (.inl lj))
    (proper i j ne (.inl li) (.inl lj))

theorem dyadic_of_minSignedEulerGenus_packing (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (large : 56*max 0 ((minSignedEulerGenus G cube : Int) -
      2*(Nat.card G.ConnectedComponent : Int)) +
      14*(ChartGates.c5Packing G : Int) < (Fintype.card V : Int)) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle∧(w.length=8∨w.length=16) := by
  by_cases good : ∃ u,∃ w : G.Walk u u,w.IsCycle∧w.length=8
  · obtain ⟨u,w,hw,h⟩ := good
    exact ⟨u,w,hw,.inl h⟩
  have no8 (u) (w : G.Walk u u) (h : w.IsCycle) : w.length≠8 :=
    fun e=>good ⟨u,w,h,e⟩
  obtain ⟨S,hS⟩ := minSignedEulerGenus_attained G cube
  have b := signed_pentagons_le_graph_packing G S.1 S.2 cube girth no8
  have c : (signedPentagonCount G S.1 S.2 : Int) ≤ ChartGates.c5Packing G := by exact_mod_cast b
  rw [← hS] at large
  change 56*max 0 (((Int.toNat (2*(Nat.card G.ConnectedComponent : Int)-
    signedQuantitativeEuler G S.1 S.2)) : Int)-2*(Nat.card G.ConnectedComponent : Int)) +
    14*(ChartGates.c5Packing G : Int) < (Fintype.card V : Int) at large
  rw [SignedEulerOptimization.penalty_of_genus] at large
  exact girth_five_of_signed_cubic_rotation G S.1 S.2 cube girth (by omega)

#print axioms dyadic_of_minSignedEulerGenus_packing
end EGRotation


namespace EGRotation
variable {V : Type*} [Fintype V] [BEq V] [LawfulBEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem dyadic_of_minSignedEulerGenus_census (cube : ∀ v,G.degree v=3)
    (girth : ∀ u (w : G.Walk u u),w.IsCycle→5≤w.length)
    (large : 56*max 0 ((minSignedEulerGenus G cube : Int) -
      2*(Nat.card G.ConnectedComponent : Int)) +
      14*(ChartGates.c5Census G : Int) < (Fintype.card V : Int)) :
    ∃ u,∃ w : G.Walk u u,w.IsCycle∧(w.length=8∨w.length=16) := by
  apply dyadic_of_minSignedEulerGenus_packing G cube girth
  have h : (ChartGates.c5Packing G : Int) ≤ ChartGates.c5Census G := by
    exact_mod_cast ChartGates.c5Packing_le_census G
  omega
#print axioms dyadic_of_minSignedEulerGenus_census
end EGRotation


namespace ChartGates
universe u v
variable {V : Type u} {I : Type v} [BEq V] [LawfulBEq V]
variable [Fintype V]

/-- At girth at least five a simple C6 is chordless, so this support
specifies an undirected C6. -/
noncomputable def C6Support (G : SimpleGraph V) (S : Finset V) : Prop := by
  classical
  exact ∃ p : List V, p.length=6 ∧ p.Nodup ∧ p.toFinset=S ∧
    ∀ a b,(a,b)∈rawPairs p→G.Adj a b

noncomputable def c6Census (G : SimpleGraph V) : Nat := by
  classical
  exact (Finset.univ.filter (C6Support G)).card

theorem faceHex_count_le_census [Fintype I] (G : SimpleGraph V) (r : I→List V)
    (adj : ∀ i a b,(a,b)∈rawPairs (r i)→G.Adj a b)
    (simple : ∀ i,(r i).length=6→(r i).Nodup)
    (proper : ∀ i j,i≠j→(r i).length=6→(r j).length=6→ProperFaces (r i) (r j)) :
    (Finset.univ.filter (fun i=>(r i).length=6)).card≤c6Census G := by
  classical
  let F := Finset.univ.filter (fun i=>(r i).length=6)
  let f : I→Finset V := fun i=>(r i).toFinset
  have inj : Set.InjOn f (F : Set I) := by
    intro i hi j hj h
    by_contra ne
    have il : (r i).length=6 := (Finset.mem_filter.mp hi).2
    have jl : (r j).length=6 := (Finset.mem_filter.mp hj).2
    have all (x : V) (hx : x∈r i) : (r j).contains x=true := by
      apply List.contains_iff_mem.mpr
      apply List.mem_toFinset.mp
      have hx' : x∈f i := List.mem_toFinset.mpr hx
      rw [h] at hx'
      exact hx'
    have fi : (r i).filter (fun x=>(r j).contains x)=r i :=
      List.filter_eq_self.mpr all
    have cap := ((proper_character _ _ (simple i il)).mp (proper i j ne il jl)).1
    rw [fi,il] at cap
    omega
  have sub : F.image f ⊆ (Finset.univ.filter (C6Support G)) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
    have e := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,r i,e,simple i e,rfl,adj i⟩
  change F.card≤c6Census G
  rw [← Finset.card_image_of_injOn inj]
  exact Finset.card_le_card sub
#print axioms faceHex_count_le_census
end ChartGates
