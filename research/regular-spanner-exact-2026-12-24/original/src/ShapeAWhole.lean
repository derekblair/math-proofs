import ShapeACosts
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
variable {n:ℕ}
theorem shapeA_original_cheap_impossible {I:Type*} [DecidableEq I] [Fintype I]
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (b:Fin n) (col:Fin n→Option I)
    (sup:I→Fin n) (T:I→Finset (Fin n)) (h:Fin n→ℕ)
    {d p a τ w:ℕ}
    (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hpar:(d*p)%2=0)
    (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (hb:b∉W) (hUW:U⊆W) (hU:U.card=d)
    (hW:W.card=a+d) (hτ:τ=∑ v∈W,h v) (hw:2*w=a+τ)
    (hwE:(insideEdges A W).card=w+d)
    (hcheap:w+2≤p+sFor d p) (hwk:w<d+p-1)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hQsym:∀ x y,Q x y↔Q y x)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hinj:Function.Injective sup)
    (hsW:∀ i,sup i∉W) (hWT:∀ i,Disjoint W (T i))
    (hT:∀ i,(T i).Nonempty) (hsind:∀ i l,A (sup i) (sup l)=false)
    (hleaf:∀ i,∀ l∈T i,∀ x,A l x=true↔x=sup i)
    (hpart:∀ x∉W,∃ i,x∈insert (sup i) (T i))
    (hbase:∀ v∈W,∀ i,A v (sup i)=true↔col v=some i)
    (hcol:∀ x∈W,col x=none↔x∈U)
    (hdeg:∀ v∈W,(nbr A v∩W).card=h v+(if v∈U then 2 else 1))
    (hminimal:∀ A':Fin n→Fin n→Bool,
      (∀ x y,A' x y=A' y x)→(∀ x,A' x x=false)→
      (∀ x y,A' x y=true→Q x y)→(∀ x y,Q x y→near A' x y)→
      (edgeSet A).card≤(edgeSet A').card) : False := by
  let E:=fun i=>insert (sup i) (T i)
  have hExt:=regular_support_partition W sup T A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i,E i⊆univ\W) ∧ (∀ i j,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i,(E i).card+(W.filter (fun v=>A v (sup i)=true)).card=(d+p-1)+1) ∧
    ∀ v∈W,∀ i,∀ x∈E i,Q v x↔A v (sup i)=true at hExt
  obtain ⟨hE,_,hsize,hQE⟩:=hExt
  have hQext:∀ v∈W,∀ i,∀ y∈E i,Q v y↔col v=some i:=fun v hv i y hy=>(hQE v hv i y hy).trans (hbase v hv i)
  have hUc:∀ x∈U,col x=none:=fun x hx=>(hcol x (hUW hx)).mpr hx
  obtain ⟨hQW,hQnear⟩:=U_partner_near A Q W U col E hUW hUc hAQ hcover hpart hQext
  obtain ⟨q,hq,hUK⟩:=shapeA_one_K A Q W U b col E h hb hUW hU (by omega) (by omega) hW hτ hw hwk hs hl hQloop hQdeg hUc hAQ hcover hpart hQext hdeg
  let K:=comp (inducedAdj A W) b q
  let O:=W\K
  let L:=K\U
  let r:=K.card-(d+p)
  let m:=(insideEdges A K).card+2-K.card
  let e:=(insideEdges A O).card
  have hgeo:=root_component_geometry A Q W U b q (by omega : 1≤d) (by omega : 1≤p) hb hq hU hUK hs hl hQloop hQdeg hQW hQnear hwE
  change K⊆W ∧ (∀ x∈K,∀ y∈W,A x y=true→y∈K) ∧ (∀ x∈O,∀ y∈W,A x y=true→y∈O) ∧
    (∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet (reindex A K)) a b) ∧ K=U∪L ∧ Disjoint U L ∧ L.card=p+r ∧ 1≤m ∧ (insideEdges A K).card+2=K.card+m ∧ w+2=p+m+r+e at hgeo
  obtain ⟨hKW,hKclosed,hOclosed,hconn,hK,hUL,hL,hm,he,hcost⟩:=hgeo
  have hcheap':m+r+e≤sFor d p:=by omega
  have hOcap:∀ i,(O.filter (fun v=>col v=some i)).card≤e:=by
    apply minimal_outside_colour_cap A Q W O b col sup (subset_trans (sdiff_subset) (subset_rfl)) (fun hx=>hb (mem_sdiff.mp hx).1) hs hl hAQ
    · intro x y hq
      rcases hcover x y hq with he|he|⟨z,_,hxz,hzy⟩
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨z,hxz,hzy⟩)
    · exact hsW
    · intro x hx i hi
      exact (hbase x (mem_sdiff.mp hx).1 i).mpr hi
    · intro x hx y hy hA i hi
      obtain ⟨j,hj⟩:=hpart y hy
      rcases mem_insert.mp hj with he|he
      · have hA': A x (sup j)=true:=by rwa [←he]
        have hjc:col x=some j:=(hbase x (mem_sdiff.mp hx).1 j).mp hA'
        rw [hi] at hjc
        have hij:i=j:=Option.some.inj hjc
        exact he.trans (congrArg sup hij.symm)
      · have hh:= (hleaf j y he x).mp (by rw [hs]; exact hA)
        exact (hsW j (hh ▸ (mem_sdiff.mp hx).1)).elim
    · exact hOclosed
    · intro x hx
      have hh:=hdeg x (mem_sdiff.mp hx).1
      have hxu:x∉U:=fun h=>(mem_sdiff.mp hx).2 (hUK h)
      simp [hxu] at hh
      have hpos:0<(nbr A x∩W).card:=by omega
      obtain ⟨y,hy⟩:=card_pos.mp hpos
      exact ⟨y,(mem_inter.mp hy).2,(mem_filter.mp (mem_inter.mp hy).1).2⟩
    · exact hminimal
  have hsize':∀ i,(E i).card+(W.filter (fun v=>col v=some i)).card=d+p:=by
    intro i
    have hh:W.filter (fun v=>A v (sup i)=true)=W.filter (fun v=>col v=some i):=by
      ext v; simp only [mem_filter]
      constructor
      · intro ⟨hv,hA⟩; exact ⟨hv,(hbase v hv i).mp hA⟩
      · intro ⟨hv,hc⟩; exact ⟨hv,(hbase v hv i).mpr hc⟩
    have hs:=hsize i
    rw [hh] at hs
    omega
  have hLcol:∀ x∈L,∃ i,col x=some i:=by
    intro x hx
    have hxW:=hKW (mem_sdiff.mp hx).1
    have hxu: x∉U:=(mem_sdiff.mp hx).2
    cases he:col x with
    | none => exact (hxu ((hcol x hxW).mp he)).elim
    | some i => exact ⟨i,rfl⟩
  obtain ⟨_,hUcK,hLcK,hcoverK⟩:=original_partner_counts W K U L E col A Q (by omega : 1≤d) hKW hUL hK hU hL hQdeg hQloop hAQ hcover hE hpart hQext hsize' hUc hLcol hOcap hKclosed
  apply original_no_hub_or_full_transfer A Q K U L hd hp hpd hpar hne42 hne43 hK hUL hU hL hs hl hQsym hAQ hUcK hLcK hcoverK hconn he hm hcheap'
  intro v hv hHub hAdj
  have hvW:=hUW hv
  have hNsub:nbr A v⊆K:=by
    intro x hx
    have hA:A v x=true:=(mem_filter.mp hx).2
    exact hKclosed v (hUK hv) x (hQW v hv x (hAQ v x hA)) hA
  have hN:nbr A v∩K=nbr A v:=inter_eq_left.mpr hNsub
  rw [hN] at hHub
  have hNW:nbr A v∩W=nbr A v:=inter_eq_left.mpr (subset_trans hNsub hKW)
  have heW:=hub_edges_erase A W v hvW hs hl
  rw [hNW,hHub,hwE] at heW
  have hc:1+(insideEdges A (W.erase v)).card≤sFor d p:=by omega
  have hdW:∀ x∈W,if x∈U then 2≤(nbr A x∩W).card else 1≤(nbr A x∩W).card:=by
    intro x hx
    rw [hdeg x hx]
    by_cases hu:x∈U <;> simp [hu]
  exact shapeA_full_hub_impossible A Q W U v col sup T (by omega) (by omega) hpd hv hUW hU hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart hbase hQW hcol hdW hHub hAdj hc
#print axioms shapeA_original_cheap_impossible
end ShapeANoHub
