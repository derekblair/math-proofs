
import StripWindowComplete
open Finset GraphClassRows Classical
namespace WindowStructure
variable {n : ℕ}
theorem generic_reach_component {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {b q v w : Fin n}
    (hb : b∉W) (hv : v∈comp (inducedAdj A W) b q)
    (h : ReachWithin A W v w) : w∈comp (inducedAdj A W) b q := by
  unfold ReachWithin at h
  induction h with
  | refl => exact hv
  | @tail x y hx hy ih =>
    obtain ⟨hxW,hyW,hxy⟩:=hy
    have hyb : y≠b := fun he=>hb (he ▸ hyW)
    exact comp_mem.mpr ⟨hyb,component_neighbor (comp_mem.mp ih).2 (comp_mem.mp ih).1 hyb (inducedAdj_true.mpr ⟨hxW,hyW,hxy⟩)⟩

theorem generic_near_component {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {b q v w : Fin n}
    (hb : b∉W) (hq : q∈W) (hv : v∈comp (inducedAdj A W) b q)
    (hw : w∈W) (hn : stripNear A W v w) : w∈comp (inducedAdj A W) b q := by
  have hvW := (mem_erase.mp (inducedComp_subset (A:=A) (z:=b) hq hv)).2
  apply generic_reach_component hb hv
  rcases hn with he|he|⟨z,hz,hvz,hzw⟩
  · subst w; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨hvW,hw,he⟩
  · exact (Relation.ReflTransGen.single ⟨hvW,hz,hvz⟩).trans (Relation.ReflTransGen.single ⟨hz,hw,hzw⟩)

theorem generic_component_opposite_cap {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {b q v : Fin n}
    (hb : b∉W) (hq : q∈W) (hX : X⊆W) (hv : v∈comp (inducedAdj A W) b q) :
    let C:=comp (inducedAdj A W) b q
    stripVertexWeight A B W X R v≤((if v∈X then (C\X).card else (C∩X).card):ℤ) := by
  classical
  dsimp only
  let C:=comp (inducedAdj A W) b q
  have hsub : nearOpposite A W (oppositeSet W X v) v⊆(if v∈X then C\X else C∩X) := by
    intro w hw
    obtain ⟨hwO,hwN⟩:=mem_filter.mp hw
    have hwW:=oppositeSet_subset hX v hwO
    have hwC:=generic_near_component hb hq hv hwW hwN
    by_cases hvZ : v∈X
    · rw [oppositeSet,ite_eq_left hvZ] at hwO
      rw [ite_eq_left hvZ]
      exact mem_sdiff.mpr ⟨hwC,(mem_sdiff.mp hwO).2⟩
    · rw [oppositeSet,ite_eq_right hvZ] at hwO
      rw [ite_eq_right hvZ]
      exact mem_inter.mpr ⟨hwC,hwO⟩
  unfold stripVertexWeight
  change ((nearOpposite A W (oppositeSet W X v) v).card:ℤ)-(stripAllowedSet A B W X R v).card≤_
  have hcard:=card_le_card hsub
  change ((nearOpposite A W (oppositeSet W X v) v).card:ℤ)-(stripAllowedSet A B W X R v).card≤((if v∈X then (C\X).card else (C∩X).card):ℤ)
  by_cases h : v∈X
  · rw [ite_eq_left h] at hcard ⊢
    omega
  · rw [ite_eq_right h] at hcard ⊢
    omega

theorem generic_component_supply {A B : Fin n→Fin n→Bool} {b q : Fin n} {W X R : Finset (Fin n)} {p : ℕ}
    (hb : b∉W) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hX : X⊆W) (hq : q∈roots (inducedAdj A W) b W)
    (hmix : ∀ v∈W,(∃ y∈X,ReachWithin A W v y) ∧ ∃ z∈W\X,ReachWithin A W v z)
    (hcap : ∀ v∈W,stripVertexWeight A B W X R v≤p) :
    let C:=comp (inducedAdj A W) b q
    let s:ℤ:=C.card
    let e:ℤ:=(insideEdges A C).card
    let f:ℤ:=∑ v∈C,stripVertexWeight A B W X R v
    2≤s ∧ s-1≤e ∧ 2*f≤s^2 ∧ f≤p*s := by
  classical
  dsimp only
  let C:=comp (inducedAdj A W) b q
  let t:=stripVertexWeight A B W X R
  let Zc:=C∩X
  let Yc:=C\X
  have hqw := (mem_erase.mp (mem_filter.mp hq).1).2
  have hqC : q∈C := comp_mem.mpr ⟨(mem_erase.mp (mem_filter.mp hq).1).1,Relation.ReflTransGen.refl⟩
  have hsub : C⊆W := subset_trans (inducedComp_subset hqw) (erase_subset _ _)
  obtain ⟨⟨x,hx,hqx⟩,⟨y,hy,hqy⟩⟩:=hmix q hqw
  have hxC:=generic_reach_component hb hqC hqx
  have hyC:=generic_reach_component hb hqC hqy
  have hne : x≠y := fun h=>(mem_sdiff.mp hy).2 (h ▸ hx)
  have hTwo : ({x,y}:Finset (Fin n))⊆C := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have h2:=card_le_card hTwo
  rw [card_insert_of_notMem (by simp [hne]),card_singleton] at h2
  have hE:=centre_component_size hs hl hq
  change C.card≤(insideEdges A C).card+1 at hE
  have hdis : Disjoint Zc Yc := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp hv').2 (mem_inter.mp hv).2
  have hpart : Zc∪Yc=C := by
    ext x
    simp only [Zc,Yc,mem_union,mem_inter,mem_sdiff]
    tauto
  have hsum : Zc.card+Yc.card=C.card := by rw [←card_union_of_disjoint hdis,hpart]
  have hcapZ : ∀ v∈Zc,t v≤(Yc.card:ℤ) := by
    intro v hv
    have hh:=generic_component_opposite_cap (A:=A) (B:=B) (R:=R) hb hqw hX (mem_inter.mp hv).1
    simpa [ite_eq_left (mem_inter.mp hv).2] using hh
  have hcapY : ∀ v∈Yc,t v≤(Zc.card:ℤ) := by
    intro v hv
    have hh:=generic_component_opposite_cap (A:=A) (B:=B) (R:=R) hb hqw hX (mem_sdiff.mp hv).1
    simpa [ite_eq_right (mem_sdiff.mp hv).2] using hh
  have hf : ∑ v∈C,t v≤2*(Zc.card:ℤ)*(Yc.card:ℤ) := by
    have hZsum:=sum_le_sum hcapZ
    have hYsum:=sum_le_sum hcapY
    simp only [sum_const,nsmul_eq_mul] at hZsum hYsum
    have hsplit : (∑ v∈Zc,t v)+(∑ v∈Yc,t v)=∑ v∈C,t v := by rw [←sum_union hdis,hpart]
    nlinarith only [hZsum,hYsum,hsplit]
  have hsumI : (Zc.card:ℤ)+(Yc.card:ℤ)=C.card := by exact_mod_cast hsum
  have hs2 : 2*(∑ v∈C,t v)≤(C.card:ℤ)^2 := by nlinarith only [hf,hsumI,congrArg (fun x:ℤ=>x*x) hsumI,sq_nonneg ((Zc.card:ℤ)-Yc.card)]
  have hpC : ∑ v∈C,t v≤(p:ℤ)*C.card := by
    have h:=sum_le_sum (fun v hv=>hcap v (hsub hv))
    simpa [Int.mul_comm] using h
  have heI : (C.card:ℤ)≤(insideEdges A C).card+1 := by exact_mod_cast hE
  change 2≤(C.card:ℤ) ∧ (C.card:ℤ)-1≤(insideEdges A C).card ∧ 2*(∑ v∈C,t v)≤(C.card:ℤ)^2 ∧ (∑ v∈C,t v)≤(p:ℤ)*C.card
  exact ⟨by exact_mod_cast h2,by omega,hs2,hpC⟩
#print axioms generic_component_supply

theorem generic_component_sums {A : Fin n→Fin n→Bool} {W : Finset (Fin n)} {b : Fin n}
    (hb : b∉W) (hs : ∀ x y,A x y=A y x) (weight : Fin n→ℤ) :
    let Q:=roots (inducedAdj A W) b W
    let C:=comp (inducedAdj A W) b
    (∑ q∈Q,((insideEdges A (C q)).card:ℤ))=(insideEdges A W).card ∧
    (∑ q∈Q,∑ v∈C q,weight v)=∑ v∈W,weight v := by
  classical
  dsimp only
  let Q:=roots (inducedAdj A W) b W
  let C:=comp (inducedAdj A W) b
  have hE:=centre_component_edges (W:=W) (z:=b) hs
  rw [erase_eq_of_notMem hb] at hE
  have hp:=centre_component_partition (W:=W) (z:=b) hs
  rw [erase_eq_of_notMem hb] at hp
  refine ⟨by rw [←Nat.cast_sum]; exact_mod_cast hE,?_⟩
  rw [←sum_biUnion hp.2,hp.1]
#print axioms generic_component_sums

theorem strip_u2_generic_tree {A B : Fin n→Fin n→Bool} {b : Fin n} {W Z O : Finset (Fin n)} {p : ℕ}
    (hp : 3≤p) (hb : b∉W) (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hmix : ∀ v∈W,(∃ y∈Z,ReachWithin A W v y) ∧ ∃ z∈W\Z,ReachWithin A W v z)
    (hZ : Z⊆W)
    (hcap : ∀ v∈W,stripVertexWeight A B W Z O v≤p)
    (he : (insideEdges A W).card=4*p-4)
    (hd : ((p*(4*p-3):ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W Z O v) :
    (insideEdges A W).card+1=W.card ∧
      ∀ v∈W,stripVertexWeight A B W Z O v=p := by
  classical
  let U:=roots (inducedAdj A W) b W
  let t:=stripVertexWeight A B W Z O
  let s:=fun q=>(comp (inducedAdj A W) b q).card
  let e:=fun q=>(insideEdges A (comp (inducedAdj A W) b q)).card
  let f:=fun q=>∑ v∈comp (inducedAdj A W) b q,t v
  obtain ⟨hE',hSum⟩:=generic_component_sums hb hs t
  change (∑ q∈U,(e q:ℤ))=(insideEdges A W).card at hE'
  rw [he] at hE'
  push_cast [show 4≤4*p by omega] at hE'
  change ∑ q∈U,f q=∑ v∈W,t v at hSum
  have hd' : (p:ℤ)*(4*p-3)≤∑ q∈U,f q := by
    rw [hSum]
    push_cast [show 3≤4*p by omega] at hd
    exact hd
  have hlocal : ∀ q∈U,2≤(s q:ℤ) ∧ (s q:ℤ)-1≤(e q:ℤ) ∧ 2*f q≤(s q:ℤ)^2 ∧ f q≤(p:ℤ)*s q := by
    intro q hq
    exact generic_component_supply hb hs hl hZ hq hmix hcap
  obtain ⟨c,hc,hU,hec,hfc⟩:=strip_u2_single_component U (p:ℤ) (fun q=>(s q:ℤ)) (fun q=>(e q:ℤ)) f (by exact_mod_cast hp) hlocal hE' hd'
  have hW : W=comp (inducedAdj A W) b c := by
    have hp:=centre_component_partition (W:=W) (z:=b) hs
    change U.biUnion (comp (inducedAdj A W) b)=W.erase b ∧ _ at hp
    rw [erase_eq_of_notMem hb,hU] at hp
    simpa using hp.1.symm
  have heW : (insideEdges A W).card+1=W.card := by
    rw [hW]
    change (e c).succ=s c
    omega
  have hfc' : (∑ v∈W,t v)=(p:ℤ)*W.card := by
    rw [hW]
    exact hfc
  refine ⟨heW,?_⟩
  intro v hv
  have hh : t v≤(p:ℤ) := hcap v hv
  by_contra! hn
  change t v≠(p:ℤ) at hn
  have hsplit : (∑ x∈W.erase v,t x)+t v=∑ x∈W,t x := sum_erase_add W t hv
  have hsub : (∑ x∈W.erase v,t x)≤(p:ℤ)*(W.card-1) := by
    have h:=sum_le_sum (s:=W.erase v) (fun x hx=>hcap x (mem_erase.mp hx).2)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem hv] at h
    have hcard : 1≤W.card := card_pos.mpr ⟨v,hv⟩
    change (∑ x∈W.erase v,t x)≤((W.card-1:ℕ):ℤ)*(p:ℤ) at h
    rw [Nat.cast_sub hcard] at h
    norm_num at h
    nlinarith only [h]
  rw [hfc'] at hsplit
  have hlt : t v<(p:ℤ) := lt_of_le_of_ne hh hn
  nlinarith only [hsub,hsplit,hlt]

#print axioms strip_u2_generic_tree
theorem strip_u2_generic_graph {A B : Fin n→Fin n→Bool} {b : Fin n} {W Z O : Finset (Fin n)} {p r t : ℕ}
    (hp : 3≤p) (hb : b∉W) (hZ : Z⊆W) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r))
    (hu : 2*p-(r+t+1)=2)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hmix : ∀ v∈W,(∃ y∈Z,ReachWithin A W v y) ∧ ∃ z∈W\Z,ReachWithin A W v z)
    (he : (insideEdges A W).card=2*p+r-1+t)
    (hc : ∀ v∈W,stripVertexWeight A B W
      Z O v≤p)
    (hd : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,
      stripVertexWeight A B W Z O v)
    (hmax : ∀ v∈W,degreeW A W v≤2*p-2) : False := by
  classical
  obtain ⟨hpr,_⟩:=strip_params hp hr hr' ht
  have hrEq : r=2*p-3 := by
    by_contra! hh
    have hrl : r≤2*p-4 := by omega
    have hmul := Nat.mul_le_mul_left (2*p) hrl
    have hs : r+t+1=2*p-2 := by omega
    rw [hs] at hpr
    zify [show 2≤2*p by omega, show 4≤2*p by omega] at hmul hpr
    nlinarith only [hmul,hpr]
  have ht0 : t=0 := by omega
  subst r; subst t
  have he' : (insideEdges A W).card=4*p-4 := by
    change (insideEdges A W).card=2*p+(2*p-3)-1+0 at he
    omega
  have hj : 2*p+(2*p-3)=4*p-3 := by omega
  rw [hj] at hd
  obtain ⟨hE,hT⟩:=strip_u2_generic_tree hp hb hs hl hmix hZ hc he' hd
  have hpos := mixed_degree_positive hmix
  have hnear : ∀ v∈W,p≤(nearOpposite A W (oppositeSet W Z v) v).card := by
    intro v hv
    have hh:=hT v hv
    change stripVertexWeight A B W Z O v=p at hh
    unfold stripVertexWeight at hh
    change ((nearOpposite A W (oppositeSet W Z v) v).card:ℤ)-(stripAllowedSet A B W Z O v).card=p at hh
    omega
  obtain ⟨y,hy,hyD⟩:=strip_tree_large_vertex hs hl hZ hp hpos hnear hE
  have h : degreeW A W y≤2*p-2 := hmax y hy
  omega

#print axioms strip_u2_generic_graph
theorem generic_strip_edge_lower {A B : Fin n→Fin n→Bool} {b : Fin n} {W Z O : Finset (Fin n)} {p j : ℕ}
    (hp : 3≤p) (hb : b∉W) (hZ : Z⊆W) (hj : j≤4*p-3)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hmix : ∀ v∈W,(∃ y∈Z,ReachWithin A W v y) ∧ ∃ z∈W\Z,ReachWithin A W v z)
    (hcap : ∀ v∈W,stripVertexWeight A B W
      Z O v≤p)
    (hd : ((p*j:ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W
      Z O v) :
    j≤(insideEdges A W).card+1 := by
  classical
  let U:=roots (inducedAdj A W) b W
  let t:=stripVertexWeight A B W Z O
  let s:=fun q=>(comp (inducedAdj A W) b q).card
  let e:=fun q=>(insideEdges A (comp (inducedAdj A W) b q)).card
  let f:=fun q=>∑ v∈comp (inducedAdj A W) b q,t v
  obtain ⟨hE',hSum⟩:=generic_component_sums hb hs t
  change (∑ q∈U,(e q:ℤ))=(insideEdges A W).card at hE'
  change ∑ q∈U,f q=∑ v∈W,t v at hSum
  have hd' : (p:ℤ)*j≤∑ q∈U,f q := by rw [hSum]; exact_mod_cast hd
  have hlocal : ∀ q∈U,2≤(s q:ℤ) ∧ (s q:ℤ)-1≤(e q:ℤ) ∧ 2*f q≤(s q:ℤ)^2 ∧ f q≤(p:ℤ)*s q := by
    intro q hq
    exact generic_component_supply hb hs hl hZ hq hmix hcap
  have hJ : (j:ℤ)≤4*p-3 := by
    have hh : (j:ℤ)+3≤4*p := by exact_mod_cast (show j+3≤4*p by omega)
    omega
  have h:=strip_component_total_lower U (p:ℤ) j (fun q=>(s q:ℤ)) (fun q=>(e q:ℤ)) f (by exact_mod_cast hp) hJ hlocal hd'
  rw [hE'] at h
  change j≤(insideEdges A W).card+1
  omega

theorem generic_strip_no {A B : Fin n→Fin n→Bool} {b : Fin n} {W Z O : Finset (Fin n)} {p r : ℕ}
    (hp : 3≤p) (hb : b∉W) (hZ : Z⊆W) (hr : p≤r) (hr' : r≤2*p-3)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hsB : ∀ x y,B x y=B y x) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false) (hZO : Disjoint Z O) (hmix : ∀ v∈W,(∃ y∈Z,ReachWithin A W v y) ∧ ∃ z∈W\Z,ReachWithin A W v z)
    (he : (insideEdges A W).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r))
    (hc : ∀ v∈W,stripVertexWeight A B W
      Z O v≤p)
    (hd : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W
      Z O v) : False := by
  classical
  let e:=(insideEdges A W).card
  let j:=2*p+r
  let t:=e-(j-1)
  let s:=r+t+1
  have hE := generic_strip_edge_lower hp hb hZ (by omega : j≤4*p-3) hs hl hmix hc hd
  change j≤e+1 at hE
  have heq : e=2*p+r-1+t := by dsimp [t,j]; omega
  change e+2≤j+HubEndpointCheck.strip p j at he
  have ht : t<HubEndpointCheck.strip p (2*p+r) := by change t<HubEndpointCheck.strip p j; omega
  have hsup:=strip_s_upper hp hr hr' ht
  change s≤2*p-2 at hsup
  have hlarge : ∀ v∈W,(closedNbrW A W v).card≤2*p-1 := by
    intro v hv
    by_contra! h
    exact strip_caseI_graph hp hr hr' ht hZ hZO hs hl hsB hlB hdis hmix hc hd heq hv (by omega)
  have hmax : ∀ v∈W,degreeW A W v≤s := by
    intro v hv
    by_contra! h
    have hcard:=closedNbrW_card hv hl
    have hlrg:=hlarge v hv
    exact strip_caseA_graph hp hr hr' ht hZ hs hl hc hd heq hv (by dsimp [s] at h; omega) hlrg
  have hU : 2≤2*p-s := by omega
  rcases (show 2*p-s=2 ∨ 2*p-s=3 ∨ 4≤2*p-s by omega) with hu|hu|hu
  · exact strip_u2_generic_graph hp hb hZ hr hr' ht hu hs hl hmix heq hc hd (fun v hv=>by
      have h:=hmax v hv
      change degreeW A W v≤2*p-2
      omega)
  · exact strip_caseB_u3_graph hp hr hr' ht hu hZ hs hl hmix hc hd heq hmax
  · exact strip_caseB_graph hp hr hr' ht hu hZ hs hl hmix hc hd heq hmax
#print axioms generic_strip_edge_lower

#print axioms generic_strip_no

noncomputable def allowedBool (P : Fin n→Fin n→Prop) (W : Finset (Fin n)) (x y : Fin n) : Bool :=
  decide (x∈W ∧ y∈W ∧ P x y)

theorem allowedBool_true {P : Fin n→Fin n→Prop} {W : Finset (Fin n)} {x y : Fin n} :
    allowedBool P W x y=true ↔ x∈W ∧ y∈W ∧ P x y := by
  classical
  simp [allowedBool]

theorem allowedBool_symm {P : Fin n→Fin n→Prop} {W : Finset (Fin n)}
    (hs : ∀ x∈W,∀ y∈W,P x y↔P y x) :
    ∀ x y,allowedBool P W x y=allowedBool P W y x := by
  intro x y
  apply Bool.eq_iff_iff.mpr
  rw [allowedBool_true,allowedBool_true]
  exact ⟨fun h=>⟨h.2.1,h.1,(hs x h.1 y h.2.1).mp h.2.2⟩,fun h=>⟨h.2.1,h.1,(hs y h.1 x h.2.1).mp h.2.2⟩⟩

theorem allowedBool_loop {P : Fin n→Fin n→Prop} {W : Finset (Fin n)}
    (hl : ∀ x∈W,¬P x x) : ∀ x,allowedBool P W x x=false := by
  intro x
  by_contra! h
  have hh : allowedBool P W x x=true := by cases he:allowedBool P W x x <;> simp_all
  obtain ⟨hx,_,hP⟩:=allowedBool_true.mp hh
  exact hl x hx hP

theorem allowedBool_nonedge {P : Fin n→Fin n→Prop} {A : Fin n→Fin n→Bool} {W : Finset (Fin n)}
    (hd : ∀ x∈W,∀ y∈W,P x y→A x y=false) :
    ∀ x y,A x y=true→allowedBool P W x y=false := by
  intro x y hA
  by_contra! h
  have hh : allowedBool P W x y=true := by cases he:allowedBool P W x y <;> simp_all
  obtain ⟨hx,hy,hP⟩:=allowedBool_true.mp hh
  have he := hd x hx y hy hP
  rw [he] at hA
  contradiction

theorem allowedBool_strip {A : Fin n→Fin n→Bool} {P : Fin n→Fin n→Prop} {W X : Finset (Fin n)}
    (hcross : ∀ x∈W,∀ y∈W,((x∈X ∧ y∉X) ∨ (y∈X ∧ x∉X)) → P x y→stripNear A W x y)
    {v w : Fin n} (hv : v∈W) (hw : w∈W) :
    stripAllowed A (allowedBool P W) W X (W\X) v w ↔ P v w := by
  constructor
  · intro h
    exact (allowedBool_true.mp h.1).2.2
  · intro h
    refine ⟨allowedBool_true.mpr ⟨hv,hw,h⟩,?_⟩
    by_cases hvX:v∈X <;> by_cases hwX:w∈X
    · exact Or.inl ⟨hvX,hwX⟩
    · exact Or.inr (Or.inr ⟨Or.inl ⟨hvX,hwX⟩,hcross v hv w hw (Or.inl ⟨hvX,hwX⟩) h⟩)
    · exact Or.inr (Or.inr ⟨Or.inr ⟨hwX,hvX⟩,hcross v hv w hw (Or.inr ⟨hwX,hvX⟩) h⟩)
    · exact Or.inr (Or.inl ⟨mem_sdiff.mpr ⟨hv,hvX⟩,mem_sdiff.mpr ⟨hw,hwX⟩⟩)

theorem strip_allowed_weight_eq {A : Fin n→Fin n→Bool} {P : Fin n→Fin n→Prop} {W X : Finset (Fin n)}
    (hcross : ∀ x∈W,∀ y∈W,((x∈X ∧ y∉X) ∨ (y∈X ∧ x∉X)) → P x y→stripNear A W x y)
    {v : Fin n} (hv : v∈W) :
    stripVertexWeight A (allowedBool P W) W X (W\X) v=
    ((nearOpposite A W (if v∈X then W\X else X) v).card:ℤ)-(W.filter (P v)).card := by
  classical
  unfold stripVertexWeight stripAllowedSet
  have he : W.filter (stripAllowed A (allowedBool P W) W X (W\X) v)=W.filter (P v) := by
    ext w
    simp only [mem_filter]
    exact ⟨fun h=>⟨h.1,(allowedBool_strip hcross hv h.1).mp h.2⟩,fun h=>⟨h.1,(allowedBool_strip hcross hv h.1).mpr h.2⟩⟩
  rw [he]

theorem generic_strip_allowed_no {A : Fin n→Fin n→Bool} {P : Fin n→Fin n→Prop} {W X : Finset (Fin n)} {b : Fin n} {p r : ℕ}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (hb : b∉W) (hX : X⊆W)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hsP : ∀ x∈W,∀ y∈W,P x y↔P y x) (hlP : ∀ x∈W,¬P x x)
    (hdP : ∀ x∈W,∀ y∈W,P x y→A x y=false)
    (hcross : ∀ x∈W,∀ y∈W,((x∈X ∧ y∉X) ∨ (y∈X ∧ x∉X)) → P x y→stripNear A W x y)
    (hmix : ∀ v∈W,(∃ y∈X,ReachWithin A W v y) ∧ ∃ z∈W\X,ReachWithin A W v z)
    (he : (insideEdges A W).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r))
    (hc : ∀ v∈W,((nearOpposite A W (if v∈X then W\X else X) v).card:ℤ)-(W.filter (P v)).card≤p)
    (hd : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,(((nearOpposite A W (if v∈X then W\X else X) v).card:ℤ)-(W.filter (P v)).card)) : False := by
  classical
  let B:=allowedBool P W
  have hdis : Disjoint X (W\X) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact (mem_sdiff.mp hv').2 hv
  have hc' : ∀ v∈W,stripVertexWeight A B W X (W\X) v≤p := by
    intro v hv
    rw [strip_allowed_weight_eq hcross hv]
    exact hc v hv
  have hd' : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W X (W\X) v := by
    have heq : (∑ v∈W,stripVertexWeight A B W X (W\X) v)=∑ v∈W,(((nearOpposite A W (if v∈X then W\X else X) v).card:ℤ)-(W.filter (P v)).card) := sum_congr rfl (fun v hv=>strip_allowed_weight_eq hcross hv)
    rw [heq]
    exact hd
  exact generic_strip_no hp hb hX hr hr' hs hl (allowedBool_symm hsP) (allowedBool_loop hlP) (allowedBool_nonedge hdP) hdis hmix he hc' hd'
#print axioms generic_strip_allowed_no

end WindowStructure
