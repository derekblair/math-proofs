import WindowFullDegree
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
noncomputable section
variable {n:ℕ}
def partnerComplement (Q:Fin n→Fin n→Prop) (x y:Fin n) : Bool:=decide (x≠y∧¬Q x y)
theorem partnerComplement_symm (Q:Fin n→Fin n→Prop) (hs:∀ x y,Q x y↔Q y x) :
    ∀ x y,partnerComplement Q x y=partnerComplement Q y x := by
  intro x y
  simp [partnerComplement,ne_comm,hs x y]
theorem partnerComplement_loop (Q:Fin n→Fin n→Prop) : ∀ x,partnerComplement Q x x=false := by
  intro x
  simp [partnerComplement]
theorem partnerComplement_degree (Q:Fin n→Fin n→Prop) {k d:ℕ}
    (hn:n=k+1+d) (hdeg:∀ x,(univ.filter (Q x)).card=k) (hloop:∀ x,¬Q x x) :
    ∀ x,GraphClassRows.d (partnerComplement Q) x=d := by
  intro x
  let T:=univ.filter (Q x)
  have hT:T⊆(univ:Finset (Fin n)).erase x:=by
    intro y hy
    have hq:Q x y:=(mem_filter.mp hy).2
    exact mem_erase.mpr ⟨fun he=>hloop x (he ▸ hq),mem_univ _⟩
  have hN:nbr (partnerComplement Q) x=univ.erase x\T:=by
    ext y
    simp [nbr,partnerComplement,T,ne_comm]
  rw [←nbr_card,hN,card_sdiff_of_subset hT,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin]
  change n-1-(univ.filter (Q x)).card=d
  rw [hdeg]
  omega
theorem partnerComplement_disjoint (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (hAQ:∀ x y,A x y=true→Q x y) :
    ∀ x y,A x y=true→partnerComplement Q x y=false := by
  intro x y h
  simp [partnerComplement,hAQ x y h]
theorem partnerComplement_cover (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (hcover:∀ x y,Q x y→stripNear A univ x y) :
    ∀ x y,partnerComplement Q x y=false→near A x y := by
  intro x y h
  by_cases he:x=y
  · exact Or.inl he
  · have hQ:Q x y:=by simpa [partnerComplement,he] using h
    simpa [near,stripNear] using hcover x y hQ
theorem original_connected_window_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {d p:ℕ}
    (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hn:n=2*d+p)
    (hpar:(d*p)%2=0) (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    2*n+HubEndpointCheck.sFor d p+1≤(edgeSet A).card+2*d+3 := by
  by_contra! h
  have hcheap:(edgeSet A).card+2*d+3≤2*n+HubEndpointCheck.sFor d p:=by omega
  obtain ⟨u,hu⟩:=connected_cheap_window_implies_full_degree A Q hd hp hpd hn hpar hne42 hne43
    hs hl hAQ hQsym hQdeg hQloop hcover hconn hcheap
  let F:=partnerComplement Q
  have hf:∀ x,GraphClassRows.d F x=d:=partnerComplement_degree Q (by omega) hQdeg hQloop
  have hNpos:0<(nbr F u).card:=by rw [nbr_card,hf]; omega
  obtain ⟨x0,hx0⟩:=card_pos.mp hNpos
  have hFx:F u x0=true:=(mem_filter.mp hx0).2
  exact cheap_window_no hd hp hpd hn hpar hne42 hne43 hs (partnerComplement_symm Q hQsym) hl (partnerComplement_loop Q)
    (partnerComplement_disjoint A Q hAQ) hf (partnerComplement_cover A Q hcover) hFx hu hcheap
#print axioms original_connected_window_lower
end
end ShapeReduction
