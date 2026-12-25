import ShapeBindA
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck ShapeANoHub
namespace ShapeReduction
variable {n:ℕ}
theorem core_shapeB_bound (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    {d p t:ℕ} (hd:3≤d) (hp:1≤p) (hpd:p≤d)
    (ht:2≤t) (hn:n=t*(d+p)+d)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hcheap:t+((edgeSet A).card-n)+2≤p+sFor d p)
    : let W:=coreW A
      let I:Type:={x:Fin n // x∈supportSet A}
      let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
      let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
      let U:=W.filter (fun x=>f x=0)
      let D:=W.filter (fun x=>f x=2)
      let w:=t+((edgeSet A).card-n)
      (∀ x∈W,f x≤2)→Fintype.card I=t+1→D.card=p→U=∅→w+d=d+p-1+(insideEdges A W).card→False := by
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let pair:=fun x:Fin n=>univ.filter (fun i:I=>x∈Z i)
  let f:=fun x:Fin n=>(pair x).card
  let U:=W.filter (fun x=>f x=0)
  let S:=W.filter (fun x=>f x=1)
  let D:=W.filter (fun x=>f x=2)
  let w:=t+((edgeSet A).card-n)
  let h:=fun x=>(nbr A x∩coreSet A).card-2
  change (∀ x∈W,f x≤2)→Fintype.card I=t+1→D.card=p→U=∅→w+d=d+p-1+(insideEdges A W).card→False
  intro hcap hI hD hU hwE
  have hIpos:0<Fintype.card I:=by omega
  obtain ⟨i0⟩:=Fintype.card_pos_iff.mp hIpos
  have hnlarge:d+p-1+1<n:=by have hh:=Nat.mul_le_mul_right (d+p) ht; omega
  have hk:2≤d+p-1:=by omega
  obtain ⟨hinj,hsW,hWT,hT,hsind,hleaf,hpart⟩:=core_support_partition A Q hk hs hl hAQ hQsym hQdeg hQloop hcover
  have hSD:Disjoint S D:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1:f x=1:=(mem_filter.mp hx).2
    have h2:f x=2:=(mem_filter.mp hy).2
    omega
  have hWD:S∪D=W:=by
    ext x
    simp only [mem_union,S,D,mem_filter]
    constructor
    · tauto
    · intro hx
      have hf:=hcap x hx
      have h0:f x≠0:=fun he=>by have hh:x∈U:=mem_filter.mpr ⟨hx,he⟩; rw [hU] at hh; simp at hh
      rcases (show f x=1∨f x=2 by omega) with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have hexcol:∀ x:Fin n,∃ c:I,x∈S→∀ j:I,A x j.val=true↔c=j:=by
    intro x
    by_cases hx:x∈S
    · have h1:f x=1:=(mem_filter.mp hx).2
      obtain ⟨i,hi⟩:=card_eq_one.mp h1
      refine ⟨i,fun _ j=>?_⟩
      have hh:j∈pair x↔j∈({i}:Finset I):=by rw [hi]
      have hxW: x∈W:=(mem_filter.mp hx).1
      constructor
      · intro hA
        have hmem:j∈pair x:=mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hxW,hA⟩⟩
        exact (mem_singleton.mp (hh.mp hmem)).symm
      · intro he
        have hj:j=i:=he.symm
        exact (mem_filter.mp (mem_filter.mp (hh.mpr (mem_singleton.mpr hj))).2).2
    · exact ⟨i0,fun h=>(hx h).elim⟩
  choose col hsingle using hexcol
  have hpair:∀ z∈D,(pair z).card=2:=fun z hz=>(mem_filter.mp hz).2
  have hdouble:∀ z∈D,∀ i:I,A z i.val=true↔i∈pair z:=by
    intro z hz i
    have hzW:z∈W:=(mem_filter.mp hz).1
    simp [pair,Z,hzW]
  have hcore:=core_W_degrees A Q hk hnlarge hs hl hAQ hQsym hQdeg hQloop hcover hconn
  change (∀ i:I,2≤(Z i).card)∧(∀ x∈W,(nbr A x∩W).card+f x=h x+2)∧_ at hcore
  have hdeg:∀ x∈S,∃ y∈S∪D,A x y=true:=by
    intro x hx
    have h1:f x=1:=(mem_filter.mp hx).2
    have hh:=hcore.2.1 x (mem_filter.mp hx).1
    have hc:0<(nbr A x∩W).card:=by omega
    obtain ⟨y,hy⟩:=card_pos.mp hc
    exact ⟨y,by rw [hWD]; exact (mem_inter.mp hy).2,(mem_filter.mp (mem_inter.mp hy).1).2⟩
  have hcheap':1+(insideEdges A (S∪D)).card≤sFor d p:=by rw [hWD]; change w+2≤p+sFor d p at hcheap; omega
  have hb:i0.val∉S∪D:=by rw [hWD]; exact hsW i0
  have hsW':∀ i:I,i.val∉S∪D:=by rw [hWD]; exact hsW
  have hWT':∀ i:I,Disjoint (S∪D) (supportLeaves A i.val):=by rw [hWD]; exact hWT
  have hpart':∀ x∉S∪D,∃ i:I,x∈insert i.val (supportLeaves A i.val):=by rw [hWD]; exact hpart
  exact shapeB_original_cheap_impossible S D col pair (fun i:I=>i.val) (fun i:I=>supportLeaves A i.val) A Q hp hpd hb hSD hD hpair hs hl hAQ hcover hQsym hQloop hQdeg hinj hsW' hWT' hT hsind hleaf hpart' hsingle hdouble hdeg hcheap'
#print axioms core_shapeB_bound
theorem shapeA_residue_lower (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) {k ρ a T w:ℕ}
    (hρ:1≤ρ) (hUW:U⊆W) (hU:U.card=ρ) (hW:W.card=a+ρ)
    (hT:T=∑ v∈W,h v) (hw:2*w=a+T)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ v∈W,(nbr A v∩W).card≤h v+1+indicator (v∈U))
    (hUdeg:∀ x∈U,(nbr A x∩W).card=h x+2) :
    k-ρ≤w := by
  have hUn:U.Nonempty:=card_pos.mp (by omega)
  obtain ⟨x,hx⟩:=hUn
  let N:=nbr A x∩W
  have hQsub:insert x (univ.filter (Q x))⊆W:=by
    intro y hy
    rcases mem_insert.mp hy with he|hy
    · exact he ▸ hUW hx
    · exact hQW x hx y (mem_filter.mp hy).2
  have hc:=card_le_card hQsub
  rw [card_insert_of_notMem (by simp [hQloop]),hQdeg,hW] at hc
  have hN:N⊆W.erase x:=by
    intro y hy
    have hne:y≠x:=by intro he; subst y; have hh:x∈nbr A x:=(mem_inter.mp hy).1; simp [nbr,hl] at hh
    exact mem_erase.mpr ⟨hne,(mem_inter.mp hy).2⟩
  have hb:=U_overlap_budget A Q W U h x (hUW hx) hx hs hl (hQloop x) (hQdeg x) (hQW x hx) (hQnear x hx) hdeg (hUdeg x hx)
  have hsum:=sum_le_sum_of_subset_of_nonneg hN (f:=h) (fun _ _ _=>Nat.zero_le _)
  have hsum2:=sum_erase_add W h (hUW hx)
  rw [←hT] at hsum2
  have hsub:N∩U⊆U.erase x:=by
    intro y hy
    exact mem_erase.mpr ⟨(mem_erase.mp (hN (mem_inter.mp hy).1)).1,(mem_inter.mp hy).2⟩
  have hcc:=card_le_card hsub
  rw [card_erase_of_mem hx,hU] at hcc
  change k+(∑ z∈N,(nbr A z∩N).card)≤2+h x+(∑ z∈N,h z)+(N∩U).card at hb
  omega
#print axioms shapeA_residue_lower
theorem W_has_edges_from_U (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W:Finset (Fin n)) (b x:Fin n) {k:ℕ}
    (hb:b∉W) (hx:x∈W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:¬Q x x) (hQdeg:(univ.filter (Q x)).card=k)
    (hQW:∀ y,Q x y→y∈W)
    (hQnear:∀ y,Q x y→stripNear A W x y) :
    k≤(insideEdges A W).card := by
  let J:=inducedAdj A W
  have hxne:x≠b:=fun he=>hb (he ▸ hx)
  obtain ⟨q,hq,hxq⟩:=root_exists (inducedAdj_symm (W:=W) hs) (b:=b) (mem_erase.mpr ⟨hxne,hx⟩)
  let C:=comp J b q
  have hqx:x∈C:=comp_mem.mpr ⟨hxne,reach_symm (inducedAdj_symm hs) hxq⟩
  have hqW:q∈W:=(mem_erase.mp (mem_filter.mp hq).1).2
  have hCW:C⊆W:=subset_trans (inducedComp_subset hqW) (erase_subset _ _)
  have hsub:insert x (univ.filter (Q x))⊆C:=by
    intro y hy
    rcases mem_insert.mp hy with he|hy
    · exact he ▸ hqx
    · have hq':Q x y:=(mem_filter.mp hy).2
      exact generic_near_component hb hqW hqx (hQW y hq') (hQnear y hq')
  have hh:=card_le_card hsub
  rw [card_insert_of_notMem (by simp [hQloop]),hQdeg] at hh
  have hsize:=centre_component_size hs hl hq
  change C.card≤(insideEdges A C).card+1 at hsize
  have hEsub:insideEdges A C⊆insideEdges A W:=by
    intro e he
    obtain ⟨he0,h1,h2⟩:=mem_filter.mp he
    exact mem_filter.mpr ⟨he0,hCW h1,hCW h2⟩
  have hE:=card_le_card hEsub
  omega
#print axioms W_has_edges_from_U
theorem classified_shapeA_low_residue (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k ρ t:ℕ}
    (hk:2≤k) (hρ:1≤ρ) (ht:2≤t)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    let W:=coreW A
    let I:Type:={x:Fin n // x∈supportSet A}
    let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
    let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
    let U:=W.filter (fun x=>f x=0)
    let w:=t+((edgeSet A).card-n)
    Fintype.card I=t→U.card=ρ→(insideEdges A W).card=w+ρ→k-ρ≤w := by
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let w:=t+((edgeSet A).card-n)
  change Fintype.card I=t→U.card=ρ→(insideEdges A W).card=w+ρ→k-ρ≤w
  intro hI hU hwE
  have hi:0<Fintype.card I:=by omega
  obtain ⟨b⟩:=Fintype.card_pos_iff.mp hi
  obtain ⟨hinj,hsW,hWT,hT,hsind,hleaf,hpart⟩:=core_support_partition A Q hk hs hl hAQ hQsym hQdeg hQloop hcover
  have hExt:=regular_support_partition W (fun i:I=>i.val) (fun i:I=>supportLeaves A i.val) A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  have hUW:U⊆W:=filter_subset _ _
  have hQW:∀ x∈U,∀ y,Q x y→y∈W:=by
    intro x hx y hq
    by_contra hy
    obtain ⟨i,hi⟩:=hpart y hy
    have hA: A x i.val=true:=(hExt.2.2.2 x (hUW hx) i y hi).mp hq
    have hxZi:x∈Z i:=mem_filter.mpr ⟨hUW hx,hA⟩
    have hh:0<f x:=card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hxZi⟩⟩
    have h0:f x=0:=(mem_filter.mp hx).2
    omega
  have hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y:=by
    intro x hx y hq
    rcases hcover x y hq with he|he|⟨z,_,hxz,hzy⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨z,hQW x hx z (hAQ x z hxz),hxz,hzy⟩)
  have hUn:U.Nonempty:=card_pos.mp (by omega)
  obtain ⟨x,hx⟩:=hUn
  have hh:=W_has_edges_from_U A Q W b.val x (hsW b) (hUW hx) hs hl (hQloop x) (hQdeg x) (hQW x hx) (hQnear x hx)
  omega
#print axioms classified_shapeA_low_residue
theorem cheap_nonexceptional_reduces_large_U
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {d p t:ℕ}
    (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hpar:(d*p)%2=0)
    (hne42:(d,p)≠(4,2)) (hne43:(d,p)≠(4,3))
    (ht:2≤t) (hn:n=t*(d+p)+d)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=d+p-1)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hminimal:∀ A':Fin n→Fin n→Bool,
      (∀ x y,A' x y=A' y x)→(∀ x,A' x x=false)→
      (∀ x y,A' x y=true→Q x y)→(∀ x y,Q x y→near A' x y)→
      (edgeSet A).card≤(edgeSet A').card)
    (hcheap:t+((edgeSet A).card-n)+2≤p+sFor d p)
    (hwsmall:t+((edgeSet A).card-n)≤d+p-1-3) :
    let W:=coreW A
    let I:Type:={x:Fin n // x∈supportSet A}
    let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
    let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
    let U:=W.filter (fun x=>f x=0)
    let D:=W.filter (fun x=>f x=2)
    D=∅ ∧ Fintype.card I<t ∧ d+p+d≤U.card := by
  have hn':n=t*((d+p-1)+1)+d:=by
    have he:d+p-1+1=d+p:=by omega
    rw [he]; exact hn
  have hcase:=original_shape_cases A Q (by omega : 5≤d+p-1) ht (by omega : 1≤d) (by omega : d≤d+p-1) hn'
    hs hl hAQ hQsym hQdeg hQloop hcover hconn hwsmall
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let D:=W.filter (fun x=>f x=2)
  let w:=t+((edgeSet A).card-n)
  change (∀ x∈W,f x≤2)∧((D=∅∧Fintype.card I=t∧U.card=d∧(insideEdges A W).card=w+d)∨(Fintype.card I=t+1∧D.card=d+p-1+1-d∧U=∅∧w+d=d+p-1+(insideEdges A W).card)∨(D=∅∧Fintype.card I<t∧d+p-1+1+d≤U.card)) at hcase
  obtain ⟨hcap,hcase⟩:=hcase
  change D=∅ ∧ Fintype.card I<t ∧ d+p+d≤U.card
  rcases hcase with ⟨hD,hI,hU,he⟩|⟨hI,hD,hU,he⟩|⟨hD,hI,hU⟩
  · exact (core_shapeA_bound A Q hd hp hpd hpar hne42 hne43 ht hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hminimal hcheap (by omega) hcap hD hI hU he).elim
  · exact (core_shapeB_bound A Q (by omega : 3≤d) (by omega : 1≤p) hpd ht hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hcheap hcap hI (by omega : D.card=p) hU he).elim
  · exact ⟨hD,hI,by omega⟩
#print axioms cheap_nonexceptional_reduces_large_U

theorem cheap_low_residue_reduces_large_U
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k t ρ:ℕ}
    (hk:5≤k) (ht:2≤t) (hρ:1≤ρ) (hρk:ρ≤k) (hn:n=t*(k+1)+ρ)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hwsmall:t+((edgeSet A).card-n)≤k-3)
    (hcheap:t+((edgeSet A).card-n)<k-ρ) :
    let W:=coreW A
    let I:Type:={x:Fin n // x∈supportSet A}
    let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
    let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
    let U:=W.filter (fun x=>f x=0)
    let D:=W.filter (fun x=>f x=2)
    D=∅ ∧ Fintype.card I<t ∧ k+1+ρ≤U.card := by
  have hcase:=original_shape_cases A Q hk ht hρ hρk hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hwsmall
  obtain ⟨_,hcase⟩:=hcase
  rcases hcase with ⟨_,hI,hU,he⟩|⟨_,_,_,he⟩|h
  · have hh:=classified_shapeA_low_residue A Q (by omega : 2≤k) hρ ht hs hl hAQ hQsym hQdeg hQloop hcover hI hU he
    omega
  · omega
  · exact h
#print axioms cheap_low_residue_reduces_large_U
end ShapeReduction
