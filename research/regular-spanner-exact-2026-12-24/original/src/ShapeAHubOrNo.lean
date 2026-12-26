import ShapeAHubComplete
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
variable {n:ℕ}
theorem original_no_hub_or_full_transfer
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) (K U L:Finset (Fin n))
    {d p r m e:ℕ} (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hpar:(d*p)%2=0)
    (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (hK:K=U∪L) (hUL:Disjoint U L) (hU:U.card=d) (hL:L.card=p+r)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQsym:∀ x y,Q x y↔Q y x) (hAQ:∀ x y,A x y=true→Q x y)
    (hUcount:∀ x∈U,(K.filter (fun y=>y≠x∧¬Q x y)).card=r)
    (hLcount:∀ x∈L,d≤(K.filter (fun y=>y≠x∧¬Q x y)).card+e)
    (hcover:∀ x∈U,∀ y∈K,Q x y→stripNear A K x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet (reindex A K)) a b)
    (he:(insideEdges A K).card+2=K.card+m) (hm:1≤m) (hcheap:m+r+e≤sFor d p)
    (hnoHub:∀ x∈U,(nbr A x∩K).card=d+p-1→(∀ y∈U.erase x,A x y=true)→False) : False := by
  let A':=reindex A K
  let B':=reindex (complementQ Q) K
  let D:=univ.filter (fun i:Fin K.card=>pick K i∈U)
  let L':=univ.filter (fun i:Fin K.card=>pick K i∈L)
  have hcardK:K.card=d+p+r:=by rw [hK,card_union_of_disjoint hUL,hU,hL]; omega
  have hDK:D.card=d:=by
    have hh:(K.filter (fun x=>x∈U))=U:=by
      ext x
      have hu:U⊆K:=by rw [hK]; exact subset_union_left
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hu h,h⟩⟩
    dsimp [D]
    rw [card_filter]
    have hh':(∑ i:Fin K.card,indicator (pick K i∈U))=∑ x∈K,indicator (x∈U):=sum_reindex K (fun x=>indicator (x∈U))
    change (∑ i:Fin K.card,indicator (pick K i∈U))=d
    rw [hh',show (∑ x∈K,indicator (x∈U))=(K.filter (fun x=>x∈U)).card by simp only [indicator,card_filter],hh,hU]
  have hLK:L'.card=p+r:=by
    have hh:(K.filter (fun x=>x∈L))=L:=by
      ext x
      have hu:L⊆K:=by rw [hK]; exact subset_union_right
      simp only [mem_filter]
      exact ⟨fun h=>h.2,fun h=>⟨hu h,h⟩⟩
    dsimp [L']
    rw [card_filter]
    have hh':(∑ i:Fin K.card,indicator (pick K i∈L))=∑ x∈K,indicator (x∈L):=sum_reindex K (fun x=>indicator (x∈L))
    change (∑ i:Fin K.card,indicator (pick K i∈L))=p+r
    rw [hh',show (∑ x∈K,indicator (x∈L))=(K.filter (fun x=>x∈L)).card by simp only [indicator,card_filter],hh,hL]
  have hDL:Disjoint D L':=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hUL (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hpart:D∪L'=univ:=by
    ext x
    have hx:(pick K x)∈U∪L:=Eq.mp (congrArg (fun T:Finset (Fin n)=>pick K x∈T) hK) (pick_mem K x)
    rw [mem_union] at hx
    simp [D,L',hx]
  have hsB : ∀ x y,B' x y=B' y x:=by
    intro x y
    change complementQ Q (pick K x) (pick K y)=complementQ Q (pick K y) (pick K x)
    simp [complementQ,ne_comm,hQsym]
  have hlB:∀ x,B' x x=false:=by intro x; simp [B',reindex,complementQ]
  have hdis:∀ x y,A' x y=true→B' x y=false:=by
    intro x y h
    change complementQ Q (pick K x) (pick K y)=false
    have hq:=hAQ (pick K x) (pick K y) h
    simp [complementQ,hq]
  have hdegB:∀ x,GraphClassRows.d B' x=(K.filter (fun y=>y≠pick K x∧¬Q (pick K x) y)).card:=by
    intro x
    rw [show B'=reindex (complementQ Q) K from rfl,reindex_degree]
    congr 1
    ext y
    simp [nbr,complementQ,and_comm]
  have hcover':∀ x y,x∈D→B' x y=false→near A' x y:=by
    intro x y hx hy
    have hxU:pick K x∈U:=(mem_filter.mp hx).2
    by_cases hxy:x=y
    · exact Or.inl hxy
    have hneq:pick K y≠pick K x:=fun h=>hxy ((pick K).injective h).symm
    have hq:Q (pick K x) (pick K y):=by
      change complementQ Q (pick K x) (pick K y)=false at hy
      simpa [complementQ,hneq] using hy
    rcases hcover (pick K x) hxU (pick K y) (pick_mem K y) hq with he|he|⟨z,hzK,hxz,hzy⟩
    · exact (hxy ((pick K).injective he)).elim
    · exact Or.inr (Or.inl he)
    · obtain ⟨i,hi⟩:=pick_surj K z hzK
      exact Or.inr (Or.inr ⟨i,by change A (pick K x) (pick K i)=true; rwa [hi],by change A (pick K i) (pick K y)=true; rwa [hi]⟩)
  have hBS:∀ x∈D,GraphClassRows.d B' x=r:=fun x hx=>by rw [hdegB]; exact hUcount _ (mem_filter.mp hx).2
  have he':(edgeSet A').card+2=K.card+m:=by rw [show A'=reindex A K from rfl,reindex_edges]; exact he
  have hS:=sFor_le_dminus2 hd hp hpd hpar hne42 hne43
  have hno:∀ x∈D,GraphClassRows.d A' x≠d+p-1:=by
    intro x hx hxdeg
    have hhigh:m+r+e<GraphClassRows.d A' x:=by omega
    obtain ⟨_,hAdj⟩:=high_forces_hub A' B' D hp hcardK hDK (fun x y=>hs _ _) (fun x=>hl _) hlB hdis hBS hcover' hconn he' (by omega : m+r+e<d-1) hx hhigh
    have hxU:pick K x∈U:=(mem_filter.mp hx).2
    apply hnoHub (pick K x) hxU
    · rw [←reindex_degree (G:=A) K x]; exact hxdeg
    · intro y hy
      have hyK:y∈K:=by rw [hK]; exact mem_union_left _ (mem_erase.mp hy).2
      obtain ⟨i,hi⟩:=pick_surj K y hyK
      have hiD:i∈D:=by apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; rw [hi]; exact (mem_erase.mp hy).2
      have hix:i≠x:=by intro he; subst i; exact (mem_erase.mp hy).1 hi.symm
      have hh:=hAdj i (mem_erase.mpr ⟨hix,hiD⟩)
      change A (pick K x) (pick K i)=true at hh
      rwa [hi] at hh
  exact no_hub_impossible A' B' D L' hd hp hpd hpar hne42 hne43 hcardK hDK hLK hDL hpart
    (fun x y=>hs _ _) (fun x=>hl _) hsB hlB hdis
    (fun x hx=>by rw [hdegB]; exact hUcount _ (mem_filter.mp hx).2)
    (fun x hx=>by rw [hdegB]; exact hLcount _ (mem_filter.mp hx).2)
    hcover' hconn (by rw [show A'=reindex A K from rfl,reindex_edges]; exact he) hm hcheap
    hno
#print axioms original_no_hub_or_full_transfer
end ShapeANoHub
