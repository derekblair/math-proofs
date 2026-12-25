import TwoFactorSmall
open scoped BigOperators
namespace SeedTree
open Finset
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem adjacent_root_leaf_count (G:SimpleGraph V) [DecidableRel G.Adj]
    (hT:G.IsTree) (p q:V) (hpq:G.Adj p q) :
    let W:=((univ:Finset V).erase p).erase q
    let N:=W.filter (fun x=>G.Adj p x∨G.Adj q x)
    let L:=N.filter (fun x=>G.degree x=1)
    let O:=W\N
    L.card≤4→O.card≤2→Fintype.card V≤10 := by
  classical
  dsimp only
  let W:=((univ:Finset V).erase p).erase q
  let N:=W.filter (fun x=>G.Adj p x∨G.Adj q x)
  let L:=N.filter (fun x=>G.degree x=1)
  let O:=W\N
  intro hL hO
  change L.card≤4 at hL
  change O.card≤2 at hO
  have hpq':p≠q:=hpq.ne
  have hW:W.card+2=Fintype.card V:=by
    dsimp [W]
    rw [card_erase_of_mem (by simp [hpq'.symm]),card_erase_of_mem (mem_univ _),card_univ]
    have h:=Fintype.card_le_of_injective (f:=fun b:Bool=>if b then p else q) (by intro a b h; cases a <;> cases b <;> simp_all)
    simp only [Fintype.card_bool] at h
    omega
  have hN:N⊆W:=filter_subset _ _
  have hLN:L⊆N:=filter_subset _ _
  have hNO:N∪O=W:=union_sdiff_of_subset hN
  have hdis:Disjoint N O:=disjoint_sdiff
  have hNW:=congrArg Finset.card hNO
  rw [card_union_of_disjoint hdis] at hNW
  have hdeg:∀ x,1≤G.degree x:=by
    intro x
    by_contra! h
    have hz:G.degree x=0:=by omega
    by_cases he:x=p
    · exact (SimpleGraph.not_reachable_of_left_degree_zero (G:=G) hpq.ne (he ▸ hz)) hpq.reachable
    · exact (SimpleGraph.not_reachable_of_left_degree_zero (G:=G) he hz) (hT.connected x p)
  have hNsum: N.card+(N.card-L.card)≤∑ x∈N,G.degree x:=by
    have hsplit:L∪(N\L)=N:=union_sdiff_of_subset hLN
    have hsd:Disjoint L (N\L):=disjoint_sdiff
    have hl:∑ x∈L,G.degree x=L.card:=by
      rw [sum_congr rfl (fun x hx=>(mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
      change L.card*1=L.card
      omega
    have hh:∑ x∈N\L,2≤∑ x∈N\L,G.degree x:=sum_le_sum (fun x hx=>by
      have h:=hdeg x
      have hn:x∈N:=(mem_sdiff.mp hx).1
      have hnL:x∉L:=(mem_sdiff.mp hx).2
      have hne:G.degree x≠1:=fun he=>hnL (mem_filter.mpr ⟨hn,he⟩)
      omega)
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hLN] at hh
    have hsumN:(∑ x∈N,G.degree x)=(∑ x∈L,G.degree x)+(∑ x∈N\L,G.degree x):=by
      calc
        _=(∑ x∈L∪(N\L),G.degree x):=congrArg (fun S:Finset V=>∑ x∈S,G.degree x) hsplit.symm
        _=_:=sum_union hsd
    change (N.card-L.card)*2≤∑ x∈N\L,G.degree x at hh
    rw [hsumN,hl]
    have hnL:=card_le_card hLN
    omega
  have hOsum:O.card≤∑ x∈O,G.degree x:=by
    have hh:=sum_le_sum (s:=O) (fun x _=>hdeg x)
    simpa using hh
  have hNp:N⊆(G.neighborFinset p).erase q∪(G.neighborFinset q).erase p:=by
    intro x hx
    obtain ⟨hxW,hxA⟩:=mem_filter.mp hx
    have hxq:x≠q:=(mem_erase.mp hxW).1
    have hxp:x≠p:=(mem_erase.mp (mem_erase.mp hxW).2).1
    rcases hxA with ha|hb
    · exact mem_union_left _ (mem_erase.mpr ⟨hxq,(G.mem_neighborFinset p x).mpr ha⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hxp,(G.mem_neighborFinset q x).mpr hb⟩)
  have hCard:=card_le_card hNp
  have hU:=card_union_le ((G.neighborFinset p).erase q) ((G.neighborFinset q).erase p)
  rw [card_erase_of_mem ((G.mem_neighborFinset p q).mpr hpq),card_erase_of_mem ((G.mem_neighborFinset q p).mpr hpq.symm),G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hU
  have hPQ:N.card+2≤G.degree p+G.degree q:=by have h1:=hdeg p; have h2:=hdeg q; omega
  have hsum:=G.sum_degrees_eq_twice_card_edges
  have hs1:=sum_erase_add (s:=(univ:Finset V)) (fun x=>G.degree x) (mem_univ p)
  have hs2:=sum_erase_add (s:=(univ:Finset V).erase p) (fun x=>G.degree x) (mem_erase.mpr ⟨hpq'.symm,mem_univ q⟩)
  change (∑ x∈W,G.degree x)+G.degree q=∑ x∈(univ:Finset V).erase p,G.degree x at hs2
  have hWsum:(∑ x∈W,G.degree x)=(∑ x∈N,G.degree x)+(∑ x∈O,G.degree x):=by
    calc
      _=(∑ x∈N∪O,G.degree x):=congrArg (fun S:Finset V=>∑ x∈S,G.degree x) hNO.symm
      _=_:=sum_union hdis
  have hEdge:G.edgeFinset.card+1=Fintype.card V:=hT.card_edgeFinset
  omega
#print axioms adjacent_root_leaf_count
end SeedTree
