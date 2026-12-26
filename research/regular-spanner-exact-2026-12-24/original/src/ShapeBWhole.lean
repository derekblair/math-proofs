import ShapeAWhole
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
variable {n:ℕ}
theorem shapeB_original_cheap_impossible {I:Type*} [DecidableEq I] [Fintype I]
    (S D:Finset (Fin n)) (col:Fin n→I) (pair:Fin n→Finset I)
    (sup:I→Fin n) (T:I→Finset (Fin n))
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    {b:Fin n} {d p:ℕ}
    (hp:1≤p) (hpd:p≤d)
    (hb:b∉S∪D) (hSD:Disjoint S D) (hD:D.card=p)
    (hpair:∀ z∈D,(pair z).card=2)
    (hs:∀ v u,A v u=A u v) (hl:∀ v,A v v=false)
    (hAQ:∀ v u,A v u=true→Q v u)
    (hcover:∀ v u,Q v u→stripNear A univ v u)
    (hQsym:∀ v u,Q v u↔Q u v)
    (hQloop:∀ v,¬Q v v) (hQdeg:∀ v,(univ.filter (Q v)).card=d+p-1)
    (hinj:Function.Injective sup)
    (hsW:∀ i,sup i∉S∪D) (hWT:∀ i,Disjoint (S∪D) (T i))
    (hT:∀ i,(T i).Nonempty) (hsind:∀ i j,A (sup i) (sup j)=false)
    (hleaf:∀ i,∀ l∈T i,∀ x,A l x=true↔x=sup i)
    (hpart:∀ x∉S∪D,∃ i,x∈insert (sup i) (T i))
    (hsingle:∀ v∈S,∀ i,A v (sup i)=true↔col v=i)
    (hdouble:∀ z∈D,∀ i,A z (sup i)=true↔i∈pair z)
    (hdeg:∀ v∈S,∃ u∈S∪D,A v u=true)
    (hcheap:1+(insideEdges A (S∪D)).card≤sFor d p) : False := by
  have hDne:D.Nonempty:=card_pos.mp (by omega)
  obtain ⟨B,hB,hmax⟩:=exists_max_image (D.image pair) (fun B=>(D.filter (fun z=>pair z=B)).card) (hDne.image _)
  obtain ⟨z,hz,hzB⟩:=mem_image.mp hB
  obtain ⟨a,c,hac,hBc⟩:=card_eq_two.mp (by rw [←hzB]; exact hpair z hz : B.card=2)
  rw [hBc] at hB hmax
  have hpair':∀ z∈D,(pair z).card=2∧pair z⊆univ:=fun z hz=>⟨hpair z hz,subset_univ _⟩
  let j:=d+1-p
  let r:=j-2*p
  let N:=1+(insideEdges A (S∪D)).card
  have hj:1≤j:=by dsimp [j]; omega
  have hk:d+p-1+2=j+2*p:=by dsimp [j]; omega
  have hcount:=shapeB_original_support_count S D univ col pair sup T A Q (mem_univ a) (mem_univ c) hac hp hj hk hb hSD hD
    (fun _ _=>mem_univ _) hpair' hB hmax hs hl hAQ hcover hQsym hQloop hQdeg hinj hsW hWT hT hsind hleaf hpart hsingle hdouble hdeg
  change 2*p*j≤N*N ∧ j+1-j/(2*p)≤N at hcount
  have hstrip:=frame_cheap_forces_strip hp hpd hcheap hcount.1 hcount.2
  change 3≤p ∧ p≤r ∧ r≤2*p-3 ∧ j=2*p+r ∧ N+1≤j+strip p j at hstrip
  obtain ⟨hp3,hr,hr',hj',hN⟩:=hstrip
  have hk':d+p-1+2=4*p+r:=by omega
  have he:(insideEdges A (S∪D)).card+2≤2*p+r+strip p (2*p+r):=by rw [←hj']; dsimp [N] at hN; omega
  exact shapeB_original_support_no S D univ col pair sup T A Q (mem_univ a) (mem_univ c) hac hp3 hr hr' hk' hb hSD hD
    (fun _ _=>mem_univ _) hpair' hB hmax hs hl hAQ hcover hQsym hQloop hQdeg hinj hsW hWT hT hsind hleaf hpart hsingle hdouble hdeg he
#print axioms shapeB_original_cheap_impossible
end ShapeANoHub
