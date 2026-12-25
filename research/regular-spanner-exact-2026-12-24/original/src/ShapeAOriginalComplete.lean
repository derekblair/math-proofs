import ShapeATransfer
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
variable {n:ℕ}
theorem shapeA_original_no_hub {I:Type*} [DecidableEq I]
    (W K U L:Finset (Fin n)) (E:I→Finset (Fin n)) (col:Fin n→Option I)
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {d p r e m:ℕ}
    (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hpar:(d*p)%2=0)
    (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (hKW:K⊆W) (hUL:Disjoint U L) (hK:K=U∪L)
    (hU:U.card=d) (hL:L.card=p+r)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hAQ:∀ x y,A x y=true→Q x y)
    (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hE:∀ i,E i⊆univ\W)
    (hEcover:∀ x∉W,∃ i,x∈E i)
    (hQext:∀ v∈W,∀ i,∀ x∈E i,Q v x↔col v=some i)
    (hsize:∀ i,(E i).card+(W.filter (fun v=>col v=some i)).card=d+p)
    (hUcol:∀ x∈U,col x=none) (hLcol:∀ x∈L,∃ i,col x=some i)
    (hO:∀ i,((W\K).filter (fun v=>col v=some i)).card≤e)
    (hKclosed:∀ x∈K,∀ y∈W,A x y=true→y∈K)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet (reindex A K)) a b)
    (he:(insideEdges A K).card+2=K.card+m) (hm:1≤m) (hcheap:m+r+e≤sFor d p)
    (hno:∀ x∈U,(nbr A x∩K).card≠d+p-1) : False := by
  obtain ⟨_,hUcount,hLcount,hcoverK⟩:=original_partner_counts W K U L E col A Q (by omega : 1≤d) hKW hUL hK hU hL hQdeg hQloop hAQ hcover hE hEcover hQext hsize hUcol hLcol hO hKclosed
  exact original_no_hub_transfer A Q K U L hd hp hpd hpar hne42 hne43 hK hUL hU hL hs hl hQsym hAQ hUcount hLcount hcoverK hconn he hm hcheap hno
#print axioms shapeA_original_no_hub
end ShapeANoHub
