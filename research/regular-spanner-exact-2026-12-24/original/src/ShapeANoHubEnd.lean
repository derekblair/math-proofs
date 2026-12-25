import ShapeANoHub
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
theorem no_hub_impossible {n d p m r e:ℕ} (A B:Fin n→Fin n→Bool) (D L:Finset (Fin n))
    (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hpar:(d*p)%2=0)
    (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (hn:n=d+p+r) (hD:D.card=d) (hL:L.card=p+r)
    (hDL:Disjoint D L) (hpart:D∪L=univ)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hsB:∀ x y,B x y=B y x) (hlB:∀ x,B x x=false)
    (hdis:∀ x y,A x y=true→B x y=false)
    (hB:∀ x∈D,GraphClassRows.d B x=r)
    (hLB:∀ x∈L,d≤GraphClassRows.d B x+e)
    (hcover:∀ x y,x∈D→B x y=false→near A x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun x y=>edgeLabel x y∈edgeSet A) a b)
    (he:(edgeSet A).card+2=n+m) (hm:1≤m)
    (hcheap:m+r+e≤sFor d p)
    (hno:∀ b∈D,GraphClassRows.d A b≠d+p-1) : False := by
  have hS:=sFor_le_dminus2 hd hp hpd hpar hne42 hne43
  obtain ⟨hcD,hcL,hsum,hslot⟩:=no_hub_frame A B D L hd hp hn hD hL hDL hpart hs hl hsB hlB hdis hB hLB hcover hconn he (by omega) (by omega) hno
  have hr:1≤r+e:=by
    by_contra! h
    have h0:r+e=0:=by omega
    rw [h0,Nat.zero_mul] at hslot
    have hpos:0<p*(d+1-p):=Nat.mul_pos (by omega) (by omega)
    omega
  let isD:Fin n→Bool:=fun x=>decide (x∈D)
  have hmem:∀ x,isD x=true↔x∈D:=by intro x; simp [isD]
  have hmemL:∀ x,isD x=false↔x∈L:=by
    intro x
    have hx:x∈D∪L:=by rw [hpart]; simp
    rw [mem_union] at hx
    have hx':¬(x∈D∧x∈L):=fun h=>Finset.disjoint_left.mp hDL h.1 h.2
    simp [isD]; tauto
  have hfilter:(univ.filter (fun x=>isD x=true))=D:=by ext x; simp [hmem]
  have hfilterL:(univ.filter (fun x=>isD x=false))=L:=by ext x; simp [hmemL]
  have hc1:(∑ x,indicator (isD x=true))=d:=by simp only [indicator]; rw [←card_filter,hfilter,hD]
  have hc2:(∑ x,indicator (isD x=false))=p+r:=by simp only [indicator]; rw [←card_filter,hfilterL,hL]
  have hdeg:∀ x,if isD x then 2≤GraphClassRows.d A x∧GraphClassRows.d A x≤m+(r+e) else 1≤GraphClassRows.d A x∧GraphClassRows.d A x≤p+(r+e)-1:=by
    intro x
    cases h:isD x
    · simp only [Bool.false_eq_true,ite_false]
      exact ⟨connected_positive hs hl (by omega) hconn x,hcL x ((hmemL x).mp h)⟩
    · simp only [ite_true]
      exact hcD x ((hmem x).mp h)
  have hneed:∀ x,isD x=true→d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v:=by
    intro x hx
    have ht:=hsum x ((hmem x).mp hx)
    rw [nbr,sum_filter] at ht
    simpa only [indicator,ite_mul,one_mul,zero_mul] using ht
  exact HubIntegrated.hub_le_no_complete hd hp hpd hpar hr hm (by omega) hslot (by omega)
    (by intro h; exact hne43 (by injection h with h1 hh; injection hh with h2 h3; simp [h1,h2])) A isD hl hs hconn (by omega) hc1 hc2 hdeg hneed
#print axioms no_hub_impossible
end ShapeANoHub
