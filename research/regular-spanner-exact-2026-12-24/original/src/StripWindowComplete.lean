import StripCaseINumeric
open Finset GraphClassRows Classical
namespace WindowStructure
set_option maxHeartbeats 3000000 in
theorem strip_caseI_graph {A B : Fin n→Fin n→Bool} {W X R : Finset (Fin n)} {p r t : ℕ} {z : Fin n}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (ht : t<HubEndpointCheck.strip p (2*p+r))
    (hX : X⊆W) (hXR : Disjoint X R)
    (hsA : ∀ x y,A x y=A y x) (hlA : ∀ x,A x x=false)
    (hsB : ∀ x y,B x y=B y x) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false)
    (hmix : ∀ v∈W,(∃ y∈X,ReachWithin A W v y) ∧ ∃ y∈W\X,ReachWithin A W v y)
    (hc : ∀ v∈W,stripVertexWeight A B W X R v≤p)
    (hdemand : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W X R v)
    (he : (insideEdges A W).card=2*p+r-1+t)
    (hz : z∈W) (hlarge : 2*p≤(closedNbrW A W z).card) : False := by
  classical
  let N:=closedNbrW A W z
  let Y:=if z∈X then W\X else X
  let a:=(N\Y).card
  let c:=(N∩Y).card
  let e:=(insideEdges A (W.erase z)).card
  let q:=N.card-2*p
  have hzY : z∉Y := by
    dsimp [Y]; split <;> simp_all
  have hzN : z∈N := mem_filter.mpr ⟨hz,Or.inl rfl⟩
  have ha1 : 1≤a := card_pos.mpr ⟨z,mem_sdiff.mpr ⟨hzN,hzY⟩⟩
  have hsize:=splitFinset_card N Y
  change a+c=N.card at hsize
  change 2*p≤N.card at hlarge
  have hsize' : a+c=2*p+q := by dsimp [q]; omega
  have hdel:=centre_delete_edges hsA hlA hz
  change e+N.card=(insideEdges A W).card+1 at hdel
  rw [he] at hdel
  have heq : e+q=r+t := by dsimp [q]; omega
  have hL3:=actual_centre_lemma3 (A:=A) (B:=B) (W:=W) (X:=X) (R:=R) (z:=z) (p:=p) hsA hlA hX hz hc
  change ∑ v∈W,stripVertexWeight A B W X R v≤((a*min p c+c*min p a+(p-c)+max (p-a) (p-c)+1+stripG e:ℕ):ℤ) at hL3
  have hL3' : p*(2*p+r)≤stripCentreL p a c+1+stripG e := by unfold stripCentreL; rw [min_comm c p,min_comm a p]; exact_mod_cast hdemand.trans hL3
  have hD : (p:ℤ)*(2*p+r)≤∑ v∈W,stripVertexWeight A B W X R v := by exact_mod_cast hdemand
  refine strip_caseI_numeric hp hr hr' ht ha1 hsize' heq hL3' ?_ ?_
  · intro ha hc'
    have hh:=actual_centre_lemma2 (A:=A) (B:=B) (W:=W) (X:=X) (R:=R) (z:=z) (p:=p) hsA hlA hsB hlB hdis hz hX hc
    change (p:ℤ)≤a→(c:ℤ)<p→
      ∑ v∈W,stripVertexWeight A B W X R v≤
      p*((a:ℤ)+c)-((c:ℤ)*(a-p)-(c:ℤ)*(c-1)+((a:ℤ)-1)*(p-c)-e)+(stripG e:ℤ) at hh
    exact hD.trans (hh (by exact_mod_cast ha) (by exact_mod_cast hc'))
  · intro hc'
    have hcI : (p:ℤ)≤c := by exact_mod_cast hc'
    obtain ⟨A2,C2,hA,hC,hAC,hL⟩:=actual_centre_lemma1 (A:=A) (B:=B) (W:=W) (X:=X) (R:=R) (z:=z) (p:=p) hsA hlA hsB hlB hdis hXR hz hX hmix hc hcI
    refine ⟨A2,C2,hA,hC,hAC,hD.trans ?_⟩
    simpa only [Y,N,a,c,e,Int.ofNat_le] using hL
#print axioms strip_caseI_graph


theorem strip_component_total_lower {ι : Type*} (Q : Finset ι) (p j : ℤ) (s e f : ι→ℤ)
    (hp : 3≤p) (hj : j≤4*p-3)
    (hlocal : ∀ q∈Q,2≤s q ∧ s q-1≤e q ∧ 2*f q≤(s q)^2 ∧ f q≤p*s q)
    (hdemand : p*j≤∑ q∈Q,f q) :
    j-1≤∑ q∈Q,e q := by
  classical
  by_contra! hE
  let g:=fun q=>f q-p*e q
  have hsum : 2*p≤∑ q∈Q,g q := by
    dsimp [g]
    rw [sum_sub_distrib,←mul_sum]
    have hm:=mul_nonneg (show 0≤p by omega) (show 0≤j-2-(∑ q∈Q,e q) by omega)
    nlinarith only [hm,hdemand]
  have hbound : ∀ q∈Q,g q≤p ∧ (0<g q→2*p≤s q ∧ e q=s q-1) := by
    intro q hq
    obtain ⟨hs,he,hf,hcap⟩:=hlocal q hq
    exact strip_comp_surplus hp hs he hf hcap
  have hpos : ∃ q∈Q,0<g q := by
    by_contra! h
    have hh:=(sum_le_sum h : ∑ q∈Q,g q≤∑ q∈Q,0)
    simp at hh
    omega
  obtain ⟨q,hq,hqpos⟩:=hpos
  have hQ:=(hbound q hq).2 hqpos
  have hrest : ∀ v∈Q.erase q,g v≤0 := by
    intro v hv
    by_contra! h
    have hvQ:=(mem_erase.mp hv).2
    have hvq:=(mem_erase.mp hv).1
    have hV:=(hbound v hvQ).2 h
    have hsub : ({v,q}:Finset ι)⊆Q := by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption
    have hnonneg : ∀ i∈Q,0≤e i := by intro i hi; have hh:=hlocal i hi; omega
    have h2 : ∑ i∈({v,q}:Finset ι),e i≤∑ i∈Q,e i :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i hi _=>hnonneg i hi)
    rw [sum_insert (by simp [hvq]),sum_singleton] at h2
    omega
  have hrest' := sum_le_sum hrest
  simp at hrest'
  have hpart:=sum_erase_add Q g hq
  have hcap:=(hbound q hq).1
  omega
#print axioms strip_component_total_lower


theorem active_strip_edge_lower {A B : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} {p j : ℕ}
    (hp : 3≤p) (hj : j≤4*p-3)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false) (hXR : Disjoint X R)
    (hcap : ∀ v∈activeVertices A b X R,stripVertexWeight A B (activeVertices A b X R)
      (X∩activeVertices A b X R) (R∩activeVertices A b X R) v≤p)
    (hd : ((p*j:ℕ):ℤ)≤∑ v∈activeVertices A b X R,stripVertexWeight A B (activeVertices A b X R)
      (X∩activeVertices A b X R) (R∩activeVertices A b X R) v) :
    j≤(insideEdges A (activeVertices A b X R)).card+1 := by
  classical
  let W:=activeVertices A b X R
  let U:=activeRoots A b X R
  let Z:=X∩W
  let O:=R∩W
  let t:=stripVertexWeight A B W Z O
  let s:=fun q=>(comp A b q).card
  let e:=fun q=>(insideEdges A (comp A b q)).card
  let f:=fun q=>∑ v∈comp A b q,t v
  have hE := active_component_edges_sum (b:=b) (X:=X) (R:=R) hs
  change (∑ q∈U,e q)=(insideEdges A W).card at hE
  have hE' : ∑ q∈U,(e q:ℤ)=(insideEdges A W).card := by rw [←Nat.cast_sum,hE]
  have hSum : ∑ q∈U,f q=∑ v∈W,t v := by
    change (∑ q∈U,∑ v∈comp A b q,t v)=∑ v∈U.biUnion (comp A b),t v
    exact (sum_biUnion (active_component_vertex_partition hs)).symm
  have hd' : (p:ℤ)*j≤∑ q∈U,f q := by rw [hSum]; exact_mod_cast hd
  have hlocal : ∀ q∈U,2≤(s q:ℤ) ∧ (s q:ℤ)-1≤(e q:ℤ) ∧ 2*f q≤(s q:ℤ)^2 ∧ f q≤(p:ℤ)*s q := by
    intro q hq
    exact active_component_supply hp hs hl hXR (inter_subset_right) hq hcap
  have hJ : (j:ℤ)≤4*p-3 := by
    have hh : (j:ℤ)+3≤4*p := by exact_mod_cast (show j+3≤4*p by omega)
    omega
  have h:=strip_component_total_lower U (p:ℤ) j (fun q=>(s q:ℤ)) (fun q=>(e q:ℤ)) f (by exact_mod_cast hp) hJ hlocal hd'
  rw [hE'] at h
  change j≤(insideEdges A W).card+1
  omega

theorem active_strip_no {A B : Fin n→Fin n→Bool} {b : Fin n} {X R : Finset (Fin n)} {p r : ℕ}
    (hp : 3≤p) (hr : p≤r) (hr' : r≤2*p-3)
    (hs : ∀ x y,A x y=A y x) (hl : ∀ x,A x x=false)
    (hsB : ∀ x y,B x y=B y x) (hlB : ∀ x,B x x=false)
    (hdis : ∀ x y,A x y=true → B x y=false) (hXR : Disjoint X R)
    (he : (insideEdges A (activeVertices A b X R)).card+2≤2*p+r+HubEndpointCheck.strip p (2*p+r))
    (hc : ∀ v∈activeVertices A b X R,stripVertexWeight A B (activeVertices A b X R)
      (X∩activeVertices A b X R) (R∩activeVertices A b X R) v≤p)
    (hd : ((p*(2*p+r):ℕ):ℤ)≤∑ v∈activeVertices A b X R,stripVertexWeight A B (activeVertices A b X R)
      (X∩activeVertices A b X R) (R∩activeVertices A b X R) v) : False := by
  classical
  let W:=activeVertices A b X R
  let Z:=X∩W
  let O:=R∩W
  let e:=(insideEdges A W).card
  let j:=2*p+r
  let t:=e-(j-1)
  let s:=r+t+1
  have hE := active_strip_edge_lower hp (by omega : j≤4*p-3) hs hl hXR hc hd
  change j≤e+1 at hE
  have heq : e=2*p+r-1+t := by dsimp [t,j]; omega
  change e+2≤j+HubEndpointCheck.strip p j at he
  have ht : t<HubEndpointCheck.strip p (2*p+r) := by change t<HubEndpointCheck.strip p j; omega
  have hsup:=strip_s_upper hp hr hr' ht
  change s≤2*p-2 at hsup
  have hZ : Z⊆W := inter_subset_right
  have hZO : Disjoint Z O := active_set_disjoint hXR
  have hmix : ∀ v∈W,(∃ y∈Z,ReachWithin A W v y) ∧ ∃ z∈W\Z,ReachWithin A W v z :=
    fun v hv=>active_within_has_colours hs hXR hv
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
  · exact strip_u2_active_graph hp hr hr' ht hu hs hl hXR heq hc hd (fun v hv=>by
      have h:=hmax v hv
      change degreeW A W v≤2*p-2
      omega)
  · exact strip_caseB_u3_graph hp hr hr' ht hu hZ hs hl hmix hc hd heq hmax
  · exact strip_caseB_graph hp hr hr' ht hu hZ hs hl hmix hc hd heq hmax
#print axioms active_strip_edge_lower
#print axioms active_strip_no


theorem cheap_window_no {G F : Fin n→Fin n→Bool} {u x0 : Fin n} {d p : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d) (hn : n=2*d+p)
    (hpar : (d*p)%2=0) (hne : (d,p)≠(4,2)) (hne' : (d,p)≠(4,3))
    (hsG : ∀ x y,G x y=G y x) (hsF : ∀ x y,F x y=F y x)
    (hlG : ∀ x,G x x=false) (hlF : ∀ x,F x x=false)
    (hdis : ∀ x y,G x y=true → F x y=false) (hf : ∀ x,GraphClassRows.d F x=d)
    (hcover : ∀ x y,F x y=false → near G x y) (hx0 : F u x0=true)
    (hu : GraphClassRows.d G u=d+p-1)
    (hcheap : (edgeSet G).card+2*d+3≤2*n+HubEndpointCheck.sFor d p) : False := by
  classical
  by_cases hstrip : HubEndpointCheck.strip p (d+1-p)=0
  · exact cheap_window_no_off_strip hd hp hp' hn hpar hne hne' hsG hsF hlG hlF hdis hf hcover hx0 hu hstrip hcheap
  have hstrip' : 0<HubEndpointCheck.strip p (d+1-p) := Nat.pos_of_ne_zero hstrip
  let K:=comp G u x0
  let O:=outside G u x0
  let r:=d-1-O.card
  let m:=(insideEdges G K).card+2-K.card
  let A:=reindex G K
  let B:=reindex F K
  obtain ⟨_,_,hKC,_⟩:=window_counts hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0
  change K.card=d+p+r at hKC
  have hconn : ∀ i j,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) i j := reindex_connected hsG hlG
  have hE : (edgeSet A).card=(insideEdges G K).card := reindex_edges K
  have hlow := connected_edges_lower (show 1≤K.card by omega) hconn
  have hpart := edge_partition (u:=u) (x0:=x0) hsG hlG
  change (edgeSet G).card=GraphClassRows.d G u+(insideEdges G K).card+(insideEdges G O).card at hpart
  have hS : m+r≤HubEndpointCheck.sFor d p := by dsimp [m]; omega
  have hstrict := HubEndpointCheck.sFor_le_dminus2 hd hp hp' hpar hne hne'
  have H:=cheap_window_full_second_hub hd hp hp' hn hpar hsG hsF hlG hlF hdis hf hcover hx0 hu hcheap
  change (d,p,m,r)=(4,3,2,1) ∨ d-1≤m+r ∨
    ∃ b : Fin K.card,F u (pick K b)=true ∧ GraphClassRows.d A b=d+p-1 ∧
      ∀ j,F u (pick K j)=true → j≠b → A b j=true at H
  rcases H with H|H|⟨b,hb,hfull,hAdj⟩
  · exact hne' (congrArg (fun t : ℕ×ℕ×ℕ×ℕ=>(t.1,t.2.1)) H)
  · omega
  · let D:Finset (Fin K.card):=univ.filter fun i=>F u (pick K i)=true
    let X:=D.erase b
    let R:=nonnbr A b
    let W:=activeVertices A b X R
    have hXR : Disjoint X R := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      have hD := (mem_filter.mp (mem_erase.mp hv).2).2
      have hvb := (mem_erase.mp hv).1
      have hA:=hAdj v hD hvb
      exact (mem_sdiff.mp hv').2 (mem_filter.mpr ⟨mem_univ _,hA⟩)
    have H:=actual_second_hub_part9_frame hp hp' hn hsG hsF hlG hlF hdis hf hcover hx0 b hb hfull hAdj hstrip' hS
    obtain ⟨hEdge,hcap,hdemand,_,_,_,_⟩:=H
    obtain ⟨hp3,hj3,hj4,_⟩:=HubEndpointCheck.strip_pos_spec hstrip'
    let j:=d+1-p
    let r2:=j-2*p
    have hj : j=2*p+r2 := by dsimp [j,r2]; omega
    have hr2 : p≤r2 := by dsimp [r2,j]; omega
    have hr2' : r2≤2*p-3 := by dsimp [r2,j]; omega
    change (insideEdges A W).card+2≤j+HubEndpointCheck.strip p j at hEdge
    change ∀ v∈W,0≤stripVertexWeight A B W (X∩W) (R∩W) v ∧ stripVertexWeight A B W (X∩W) (R∩W) v≤p at hcap
    change ((p*j:ℕ):ℤ)≤∑ v∈W,stripVertexWeight A B W (X∩W) (R∩W) v at hdemand
    rw [hj] at hEdge hdemand
    exact active_strip_no hp3 hr2 hr2' (fun i j=>hsG _ _) (fun i=>hlG _) (fun i j=>hsF _ _) (fun i=>hlF _)
      (fun i j=>hdis _ _) hXR hEdge (fun v hv=>(hcap v hv).2) hdemand
#print axioms cheap_window_no

end WindowStructure
