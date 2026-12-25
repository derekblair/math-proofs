import ShapeAFrameCheap
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeANoHub
variable {n:ℕ}
theorem shapeA_full_hub_impossible {I:Type*} [DecidableEq I] [Fintype I]
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (b:Fin n) (col:Fin n→Option I)
    (sup:I→Fin n) (T:I→Finset (Fin n))
    {d p:ℕ} (hd:1≤d) (hp:1≤p) (hpd:p≤d) (hb:b∈U) (hUW:U⊆W) (hU:U.card=d)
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
    (hUQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hcol:∀ x∈W,col x=none↔x∈U)
    (hdeg:∀ x∈W,if x∈U then 2≤(nbr A x∩W).card else 1≤(nbr A x∩W).card)
    (hHub:(nbr A b).card=d+p-1)
    (hAdj:∀ x∈U.erase b,A b x=true)
    (hcheap:1+(insideEdges A (W.erase b)).card≤sFor d p) : False := by
  let D:=nbr A b\U
  let S:=W.erase b\D
  have hf:=shapeA_full_hub_frame A Q W U b col hd hp hb hUW hU hs hl hAQ hQdeg hUQW hcol hdeg hHub hAdj
  change b∉S∪D ∧ Disjoint S D ∧ insert b (S∪D)=W ∧ D.card=p ∧
    col b=none ∧ univ.filter (Q b)=nbr A b ∧
    (∀ v∈S∪D,A v b=true↔v∈D∨col v=none) ∧
    (∀ z∈D,∃ i,col z=some i) ∧
    ∀ v∈S,∃ u∈S∪D,A v u=true at hf
  obtain ⟨hbSD,hSD,hSW,hD,hbcol,hQhub,hHubN,hDbase,hdegS⟩:=hf
  have hSW':S∪D=W.erase b:=by
    rw [←hSW,erase_insert hbSD]
  have hsW':∀ i,sup i∉insert b (S∪D):=by rw [hSW]; exact hsW
  have hWT':∀ i,Disjoint (insert b (S∪D)) (T i):=by rw [hSW]; exact hWT
  have hpart':∀ x∉insert b (S∪D),∃ i,x∈insert (sup i) (T i):=by rw [hSW]; exact hpart
  have hbase':∀ v∈insert b (S∪D),∀ i,A v (sup i)=true↔col v=some i:=by rw [hSW]; exact hbase
  let j:=d+1-p
  let r:=j-2*p
  let N:=1+(insideEdges A (S∪D)).card
  have hj:1≤j:=by dsimp [j]; omega
  have hk:d+p-1+2=j+2*p:=by dsimp [j]; omega
  have hcount:=shapeA_hub_count S D b col sup T A Q hp hj hk hD hbSD hSD hbcol hs hl hAQ hQdeg hQloop hQsym
    hcover hinj hsW' hWT' hT hsind hleaf hpart' hbase' hQhub hHubN hDbase hdegS
  change 2*p*j≤N*N ∧ j+1-j/(2*p)≤N at hcount
  have hc:N≤sFor d p:=by dsimp [N]; rw [hSW']; exact hcheap
  have hstrip:=frame_cheap_forces_strip hp hpd hc hcount.1 hcount.2
  change 3≤p ∧ p≤r ∧ r≤2*p-3 ∧ j=2*p+r ∧ N+1≤j+strip p j at hstrip
  obtain ⟨hp3,hr,hr',hj',hN⟩:=hstrip
  have hk':d+p-1+2=4*p+r:=by omega
  have hNe:(insideEdges A (S∪D)).card+2≤2*p+r+strip p (2*p+r):=by rw [←hj']; dsimp [N] at hN; omega
  exact shapeA_hub_no S D b col sup T A Q hp3 hr hr' hk' hD hbSD hSD hbcol hs hl hAQ hQdeg hQloop hQsym
    hcover hinj hsW' hWT' hT hsind hleaf hpart' hbase' hQhub hHubN hDbase hdegS hNe
#print axioms shapeA_full_hub_impossible
end ShapeANoHub
