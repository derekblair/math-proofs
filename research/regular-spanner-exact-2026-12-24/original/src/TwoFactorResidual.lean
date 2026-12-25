import TwoFactorDelete
open scoped BigOperators
namespace SeedTwoHub
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem twoFactor_residual_nonempty (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b:V) (hab:a≠b) : 0<(residual G a b).card := by
  classical
  by_contra! hr
  have hR0:residual G a b=∅:=card_eq_zero.mp (by omega)
  let H:=(G.deleteIncidenceSet a).deleteIncidenceSet b
  let C:=common G a b
  have hcap:∀ v,G.degree v+2+2≤Fintype.card V:=fun v=>((SeedBall.twoFactor_below_bound_shape G F hn hseed hdis hf he).1 v).2
  have hypos:0<((F.neighborFinset a).erase b).card:=by
    have h:=card_erase_le (s:=F.neighborFinset a) (a:=b)
    have hh:=card_le_card (show F.neighborFinset a⊆insert b ((F.neighborFinset a).erase b) from by
      intro z hz; by_cases hz':z=b
      · simp [hz']
      · simp [hz',hz])
    rw [F.card_neighborFinset_eq_degree,hf] at hh
    have hIns:=card_insert_le b ((F.neighborFinset a).erase b)
    omega
  obtain ⟨y,hy⟩:=card_pos.mp hypos
  have hyb:y≠b:=(mem_erase.mp hy).1
  have hyF:F.Adj y a:=((F.mem_neighborFinset a y).mp (mem_erase.mp hy).2).symm
  have hya:y≠a:=hyF.ne
  have hyG:¬G.Adj y a:=hdis y a hyF
  have hyW:y∈wing G b a:=by
    rcases outside_partition G a b y hya hyb with h|h|h|h
    · exact (hyG (wing_mem G a b y h).2.2.1).elim
    · exact h
    · exact (hyG ((G.mem_neighborFinset a y).mp (mem_erase.mp (mem_inter.mp h).1).2).symm).elim
    · simp [hR0] at h
  let S:=insert a (insert b (insert y (C∪(F.neighborFinset y).erase a)))
  have hcover:∀ c:H.ConnectedComponent,∃ v∈S,H.connectedComponentMk v=c:=by
    intro c
    by_cases ha:H.connectedComponentMk a=c
    · exact ⟨a,by simp [S],ha⟩
    by_cases hb:H.connectedComponentMk b=c
    · exact ⟨b,by simp [S],hb⟩
    by_cases hy':H.connectedComponentMk y=c
    · exact ⟨y,by simp [S],hy'⟩
    by_cases hC:∃ z∈C,H.connectedComponentMk z=c
    · obtain ⟨z,hz,hzc⟩:=hC
      exact ⟨z,by simp [S,hz],hzc⟩
    have hR:∀ z∈residual G a b,H.connectedComponentMk z≠c:=by simp [hR0]
    obtain ⟨x,hx,hxc⟩:=(mixedComponent G F 2 hseed (fun v=>le_of_eq (hf v)) a b hab hcap H rfl c ha hb (fun z hz he=>hC ⟨z,hz,he⟩) hR).1
    have hxF:F.Adj x y:=wing_far G F hseed a b x y hx hyW (fun h=>hy' (h.symm.trans hxc))
    have hxm:x∈(F.neighborFinset y).erase a:=mem_erase.mpr ⟨(wing_mem G a b x hx).1,(F.mem_neighborFinset y x).mpr hxF.symm⟩
    exact ⟨x,by simp [S,hxm],hxc⟩
  have hFcard:((F.neighborFinset y).erase a).card=1:=by
    rw [card_erase_of_mem ((F.mem_neighborFinset y a).mpr hyF),F.card_neighborFinset_eq_degree,hf]
  have hsize:S.card≤C.card+4:=by
    have h1:=card_insert_le a (insert b (insert y (C∪(F.neighborFinset y).erase a)))
    have h2:=card_insert_le b (insert y (C∪(F.neighborFinset y).erase a))
    have h3:=card_insert_le y (C∪(F.neighborFinset y).erase a)
    have h4:=card_union_le C ((F.neighborFinset y).erase a)
    dsimp [S]
    omega
  have hbound:=SeedComponents.card_le_edges_add_cover H S hcover
  have hid:=twoHubEdgeIdentity G a b hab
  change G.edgeFinset.card+(residual G a b).card+2=H.edgeFinset.card+Fintype.card V+C.card+hubEdge G a b at hid
  omega
theorem twoFactor_pure_spokes_cap (G F:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn:8≤Fintype.card V)
    (hseed:∀ v w,v≠w→¬F.Adj v w→G.Adj v w∨∃ z,G.Adj v z∧G.Adj z w)
    (hdis:∀ v w,F.Adj v w→¬G.Adj v w)
    (hf:∀ v,F.degree v=2)
    (he:G.edgeFinset.card+7≤2*Fintype.card V)
    (a b:V) (hab:a≠b) :
    ((univ:Finset V).filter (fun v=>G.neighborFinset v={a,b})).card≤2 := by
  classical
  obtain ⟨r,hr⟩:=card_pos.mp (twoFactor_residual_nonempty G F hn hseed hdis hf he a b hab)
  obtain ⟨hra,hrb,hrA,hrB⟩:=residual_mem G a b r hr
  have hsub:((univ:Finset V).filter (fun v=>G.neighborFinset v={a,b}))⊆F.neighborFinset r:=by
    intro v hv
    have hvN: G.neighborFinset v={a,b}:=(mem_filter.mp hv).2
    have hva:G.Adj v a:=(G.mem_neighborFinset v a).mp (by rw [hvN]; simp)
    have hvb:G.Adj v b:=(G.mem_neighborFinset v b).mp (by rw [hvN]; simp)
    have hvr:v≠r:=fun h=>hrA (h ▸ hva)
    apply (F.mem_neighborFinset r v).mpr
    by_contra hnot
    have hnot':¬F.Adj v r:=fun h=>hnot h.symm
    rcases hseed v r hvr hnot' with h|⟨z,h1,h2⟩
    · have hh:=(G.mem_neighborFinset v r).mpr h
      rw [hvN] at hh
      simp only [mem_insert,mem_singleton] at hh
      exact hh.elim hra hrb
    · have hh:=(G.mem_neighborFinset v z).mpr h1
      rw [hvN] at hh
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with h|h
      · exact hrA (h ▸ h2.symm)
      · exact hrB (h ▸ h2.symm)
  have h:=card_le_card hsub
  rwa [F.card_neighborFinset_eq_degree,hf] at h
#print axioms twoFactor_residual_nonempty
#print axioms twoFactor_pure_spokes_cap
end SeedTwoHub
