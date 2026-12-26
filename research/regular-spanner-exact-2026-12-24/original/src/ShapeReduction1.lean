import ShapeBWhole
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck
namespace ShapeReduction
variable {n:ℕ}
theorem support_neighbour_budget {I:Type*} [DecidableEq I] [Fintype I]
    (W:Finset (Fin n)) (E:I→Finset (Fin n)) (Z:I→Finset (Fin n))
    (Q:Fin n→Fin n→Prop) (a:I→ℕ) {k ex T:ℕ}
    (hEdis:∀ i j,i≠j→Disjoint (E i) (E j))
    (hEsize:∀ i,(E i).card+a i=k+1)
    (ha:∀ i,2≤a i)
    (hQext:∀ x∈W,∀ i,∀ y∈E i,Q x y↔x∈Z i)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hex:2*ex=T+∑ i,(a i-2)) :
    ∀ x∈W,let F:=univ.filter (fun i=>x∈Z i)
      F.card*(k-1)≤k+2*ex-T := by
  intro x hx
  let F:=univ.filter (fun i=>x∈Z i)
  have hdis:(↑F:Set I).PairwiseDisjoint E:=fun _ _ _ _ h=>hEdis _ _ h
  have hsub:F.biUnion E⊆univ.filter (Q x):=by
    intro y hy
    obtain ⟨i,hi,hyE⟩:=mem_biUnion.mp hy
    exact mem_filter.mpr ⟨mem_univ _,(hQext x hx i y hyE).mpr (mem_filter.mp hi).2⟩
  have hc:=card_le_card hsub
  rw [card_biUnion hdis,hQdeg] at hc
  have heq: ∀ i,(k-1)=(E i).card+(a i-2):=by
    intro i; have hh:=hEsize i; have hai:=ha i; omega
  have hsum: F.card*(k-1)=(∑ i∈F,(E i).card)+(∑ i∈F,(a i-2)):=by
    calc
      _=∑ i∈F,(k-1):=by simp
      _=_:=by rw [sum_congr rfl (fun i _=>heq i),sum_add_distrib]
  have hsum2:=sum_le_sum_of_subset_of_nonneg (subset_univ F) (f:=fun i=>a i-2) (fun _ _ _=>Nat.zero_le _)
  change F.card*(k-1)≤k+2*ex-T
  omega
#print axioms support_neighbour_budget

theorem no_triple_from_budget {k ex T t f:ℕ} (hk:5≤k) (ht:2≤t)
    (hcheap:t+ex≤k-3) (hb:f*(k-1)≤k+2*ex-T) : f≤2 := by
  by_contra! hf
  have hh:=Nat.mul_le_mul_right (k-1) hf
  omega
#print axioms no_triple_from_budget

theorem double_excess_from_budget {k ex T f:ℕ} (hk:5≤k)
    (_hT:T≤2*ex) (hf:2≤f) (hb:f*(k-1)≤k+2*ex-T) :
    k-2+T≤2*ex := by
  have hh:=Nat.mul_le_mul_right (k-1) hf
  omega
#print axioms double_excess_from_budget

theorem support_count_bound {c t k ρ s A D U ex:ℕ}
    (hk:5≤k) (hρ:ρ≤k) (hc:c=t*(k+1)+ρ)
    (hcheap:t+ex≤k-3)
    (hAupper:A≤2*ex+2*s)
    (hD:2*D≤A)
    (hcount:c+D=s*(k+1)+U) :
    s≤t+1 := by
  have hbound:s*k≤c+ex:=by
    have hs:s*(k+1)=s*k+s:=by rw [Nat.mul_add,Nat.mul_one]
    omega
  by_contra! hs
  have hmul:(t+2)*k≤s*k:=Nat.mul_le_mul_right k (by omega)
  have hce:c=t*k+t+ρ:=by rwa [Nat.mul_add,Nat.mul_one] at hc
  have hte:(t+2)*k=t*k+2*k:=by rw [Nat.add_mul]
  omega
#print axioms support_count_bound
theorem actual_support_incidence {I:Type*} [DecidableEq I] [Fintype I]
    (W:Finset (Fin n)) (Z E:I→Finset (Fin n)) (a:I→ℕ)
    {k:ℕ} (hZW:∀ i,Z i⊆W) (ha:∀ i,a i=(Z i).card)
    (hE:∀ i,E i⊆univ\W)
    (hdis:∀ i j,i≠j→Disjoint (E i) (E j))
    (hcover:∀ x∉W,∃ i,x∈E i)
    (hEsize:∀ i,(E i).card+a i=k+1)
    (hcap:∀ x∈W,(univ.filter (fun i=>x∈Z i)).card≤2) :
    let f:=fun x:Fin n=>(univ.filter (fun i=>x∈Z i)).card
    let U:=W.filter (fun x=>f x=0)
    let D:=W.filter (fun x=>f x=2)
    let S:=W.filter (fun x=>f x=1)
    let A:=∑ i,a i
    W.card=A+U.card-D.card ∧ 2*D.card≤A ∧
    n+D.card=Fintype.card I*(k+1)+U.card ∧ Disjoint S D ∧ (U∪S)∪D=W := by
  let f:=fun x:Fin n=>(univ.filter (fun i=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let D:=W.filter (fun x=>f x=2)
  let S:=W.filter (fun x=>f x=1)
  let A:=∑ i,a i
  have hpart: (U∪S)∪D=W:=by
    ext x
    simp only [U,S,D,mem_union,mem_filter]
    constructor
    · tauto
    · intro hx
      have hh:=hcap x hx
      change f x≤2 at hh
      rcases (show f x=0∨f x=1∨f x=2 by omega) with he|he|he
      · exact Or.inl (Or.inl ⟨hx,he⟩)
      · exact Or.inl (Or.inr ⟨hx,he⟩)
      · exact Or.inr ⟨hx,he⟩
  have hUS:Disjoint U S:=by
    apply Finset.disjoint_left.mpr; intro x hx hx'
    have h1: f x=0:=(mem_filter.mp hx).2
    have h2: f x=1:=(mem_filter.mp hx').2
    omega
  have hUSD:Disjoint (U∪S) D:=by
    apply Finset.disjoint_left.mpr; intro x hx hx'
    have h2:f x=2:=(mem_filter.mp hx').2
    rcases mem_union.mp hx with hx|hx
    · have h1:f x=0:=(mem_filter.mp hx).2; omega
    · have h1:f x=1:=(mem_filter.mp hx).2; omega
  have hSD:Disjoint S D:=by
    apply Finset.disjoint_left.mpr; intro x hx hx'
    exact Finset.disjoint_left.mp hUSD (mem_union_right _ hx) hx'
  have hW:=congrArg Finset.card hpart
  rw [card_union_of_disjoint hUSD,card_union_of_disjoint hUS] at hW
  have hsumA:A=∑ x∈W,f x:=by
    have hloc:∀ i,a i=∑ x∈W,indicator (x∈Z i):=by
      intro i
      have he:W.filter (fun x=>x∈Z i)=Z i:=by
        ext x
        simp only [mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨hZW i h,h⟩⟩
      calc
        a i=(W.filter (fun x=>x∈Z i)).card:=by rw [he,ha]
        _=_:=by rw [card_filter]; rfl
    dsimp [A]
    simp_rw [hloc]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    rw [show f x=(univ.filter (fun i=>x∈Z i)).card from rfl,card_filter]
    rfl
  have h0:∑ x∈U,f x=0:=sum_eq_zero (fun x hx=>(mem_filter.mp hx).2)
  have h1:∑ x∈S,f x=S.card:=by
    rw [sum_congr rfl (fun x hx=>(mem_filter.mp hx).2)]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    rfl
  have h2:∑ x∈D,f x=2*D.card:=by
    rw [sum_congr rfl (fun x hx=>(mem_filter.mp hx).2)]
    simp only [sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [←hpart,sum_union hUSD,sum_union hUS,h0,h1,h2] at hsumA
  have hEU:(univ:Finset I).biUnion E=univ\W:=by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hxE⟩:=mem_biUnion.mp hx
      exact hE i hxE
    · intro hx
      obtain ⟨i,hi⟩:=hcover x (mem_sdiff.mp hx).2
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have hEdis:(↑(univ:Finset I):Set I).PairwiseDisjoint E:=fun _ _ _ _ h=>hdis _ _ h
  have hEc:=congrArg Finset.card hEU
  rw [card_biUnion hEdis] at hEc
  have hCW:=card_sdiff_add_card_eq_card (subset_univ W)
  rw [card_univ,Fintype.card_fin] at hCW
  have hsizeSum: (∑ i,(E i).card)+A=Fintype.card I*(k+1):=by
    dsimp [A]
    rw [←sum_add_distrib,sum_congr rfl (fun i _=>hEsize i)]
    simp
  change W.card=A+U.card-D.card∧2*D.card≤A∧n+D.card=Fintype.card I*(k+1)+U.card∧Disjoint S D∧(U∪S)∪D=W
  exact ⟨by omega,by omega,by omega,hSD,hpart⟩
#print axioms actual_support_incidence
theorem U_overlap_budget (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (x:Fin n) {k:ℕ}
    (hx:x∈W) (_hxU:x∈U)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:¬Q x x) (hQdeg:(univ.filter (Q x)).card=k)
    (hQW:∀ y,Q x y→y∈W) (hQnear:∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ v∈W,(nbr A v∩W).card≤h v+1+indicator (v∈U))
    (hxdeg:(nbr A x∩W).card=h x+2) :
    let N:=nbr A x∩W
    k+(∑ z∈N,(nbr A z∩N).card)≤2+h x+(∑ z∈N,h z)+(N∩U).card := by
  let N:=nbr A x∩W
  let F:=fun z:Fin n=>(nbr A z∩W)\insert x N
  have hxN:x∉N:=by simp [N,nbr,hl]
  have hCover:univ.filter (Q x)⊆N∪N.biUnion F:=by
    intro y hy
    have hq:Q x y:=(mem_filter.mp hy).2
    have hyW:=hQW y hq
    have hyne:y≠x:=fun he=>hQloop (he ▸ hq)
    rcases hQnear y hq with he|he|⟨z,hzW,hxz,hzy⟩
    · exact (hyne he.symm).elim
    · exact mem_union_left _ (by simp [N,nbr,he,hyW])
    · by_cases hyN:y∈N
      · exact mem_union_left _ hyN
      · have hzN:z∈N:=by simp [N,nbr,hxz,hzW]
        exact mem_union_right _ (mem_biUnion.mpr ⟨z,hzN,mem_sdiff.mpr ⟨by simp [nbr,hzy,hyW],by simp [hyne,hyN]⟩⟩)
  have hbnd:=card_le_card hCover
  rw [hQdeg] at hbnd
  have hu:=card_union_le (s:=N) (t:=N.biUnion F)
  have hB:=card_biUnion_le (s:=N) (t:=F)
  have hlocal:∀ z∈N,(F z).card+(nbr A z∩N).card≤h z+indicator (z∈U):=by
    intro z hz
    have hA:A x z=true:=by simpa [N,nbr] using (mem_inter.mp hz).1
    have hxZ:x∈nbr A z∩W:=by simp [nbr,hs z x,hA,hx]
    have hsub:insert x (nbr A z∩N)⊆nbr A z∩W:=by
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hxZ
      · exact mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_inter.mp (mem_inter.mp hv).2).2⟩
    have hdis:Disjoint (F z) (insert x (nbr A z∩N)):=by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      apply (mem_sdiff.mp hv).2
      rcases mem_insert.mp hv' with rfl|hv'
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mp hv').2
    have hsub':F z∪insert x (nbr A z∩N)⊆nbr A z∩W:=union_subset (sdiff_subset) hsub
    have hc:=card_le_card hsub'
    rw [card_union_of_disjoint hdis,card_insert_of_notMem (fun hh=>hxN (mem_inter.mp hh).2)] at hc
    have hh:=hdeg z (mem_inter.mp hz).2
    omega
  have hsum:=sum_le_sum hlocal
  rw [sum_add_distrib,sum_add_distrib] at hsum
  have hEq:(∑ z∈N,indicator (z∈U))=(N∩U).card:=by
    have he:N.filter (fun z=>z∈U)=N∩U:=by ext z; simp
    rw [←he,card_filter]
    rfl
  rw [hEq] at hsum
  change N.card=h x+2 at hxdeg
  change k+(∑ z∈N,(nbr A z∩N).card)≤2+h x+(∑ z∈N,h z)+(N∩U).card
  omega
#print axioms U_overlap_budget
theorem bracket_negative {δ r:ℕ} (hδ:6≤δ) :
    δ<r*(δ-2)+δ*(δ-1-r) := by
  by_cases hr:2≤r
  · have hh:=Nat.mul_le_mul_right (δ-2) hr
    have hh':δ<2*(δ-2):=by omega
    omega
  · have hh:4≤δ-1-r:=by omega
    have hmul:=Nat.mul_le_mul_left δ hh
    omega
#print axioms bracket_negative

theorem no_U_when_low_excess
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) (W U:Finset (Fin n)) (h:Fin n→ℕ)
    {k T:ℕ} (_hk:5≤k) (hT:T=∑ v∈W,h v) (hsmall:T+8≤k)
    (hUW:U⊆W) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W)
    (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ v∈W,(nbr A v∩W).card≤h v+1+indicator (v∈U))
    (hUdeg:∀ x∈U,(nbr A x∩W).card=h x+2) : U=∅ := by
  by_contra hn
  have hUn:U.Nonempty:=nonempty_iff_ne_empty.mpr hn
  let f:=fun x=>(nbr A x∩W∩U).card
  have hbudget:∀ x∈U,k+(∑ z∈nbr A x∩W,(nbr A z∩(nbr A x∩W)).card)≤2+h x+(∑ z∈nbr A x∩W,h z)+f x:=
    fun x hx=>U_overlap_budget A Q W U h x (hUW hx) hx hs hl (hQloop x) (hQdeg x) (hQW x hx) (hQnear x hx) hdeg (hUdeg x hx)
  have hNclosed:∀ x∈U,nbr A x∩W⊆W.erase x:=by
    intro x hx y hy
    have hyne:y≠x:=by intro he; subst y; have hh:x∈nbr A x:=(mem_inter.mp hy).1; simp [nbr,hl] at hh
    exact mem_erase.mpr ⟨hyne,(mem_inter.mp hy).2⟩
  have hδmin:∀ x∈U,6≤f x:=by
    intro x hx
    have hb:=hbudget x hx
    have hh:=sum_le_sum_of_subset_of_nonneg (hNclosed x hx) (f:=h) (fun _ _ _=>Nat.zero_le _)
    have hh2:=sum_erase_add W h (hUW hx)
    rw [←hT] at hh2
    omega
  obtain ⟨x,hx,hxmin⟩:=exists_min_image U f hUn
  let N:=nbr A x∩W
  let δ:=f x
  let R:=U\insert x N
  let r:=R.card
  have hδ:6≤δ:=hδmin x hx
  have hNu:(N∩U).card=δ:=rfl
  have hxN:x∉N:=by simp [N,nbr,hl]
  have hRdis:Disjoint (insert x N) R:=by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact (mem_sdiff.mp hy').2 hy
  have hsub:(insert x N)∪R⊆W:=by
    apply union_subset
    · intro y hy; rcases mem_insert.mp hy with rfl|hy
      · exact hUW hx
      · exact (mem_inter.mp hy).2
    · exact subset_trans sdiff_subset hUW
  have hsum:=sum_le_sum_of_subset_of_nonneg hsub (f:=h) (fun _ _ _=>Nat.zero_le _)
  rw [sum_union hRdis,sum_insert hxN,←hT] at hsum
  have hRlow:∀ y∈R,δ-2≤h y:=by
    intro y hy
    have hyU: y∈U:=(mem_sdiff.mp hy).1
    have hf:=hxmin y hyU
    have hh:=card_le_card (inter_subset_left : nbr A y∩W∩U⊆nbr A y∩W)
    rw [hUdeg y hyU] at hh
    change f y≤h y+2 at hh
    change δ≤f y at hf
    omega
  have hRs:=sum_le_sum hRlow
  rw [sum_const,nsmul_eq_mul] at hRs
  change r*(δ-2)≤∑ y∈R,h y at hRs
  have hτ:∀ y∈N∩U,δ-1-r≤(nbr A y∩N).card:=by
    intro y hy
    have hyU: y∈U:=(mem_inter.mp hy).2
    have hfy:=hxmin y hyU
    have hsub':nbr A y∩W∩U⊆insert x ((nbr A y∩N)∪R):=by
      intro z hz
      have hzU: z∈U:=(mem_inter.mp hz).2
      have hzA:z∈nbr A y:=(mem_inter.mp (mem_inter.mp hz).1).1
      by_cases hzx:z=x
      · simp [hzx]
      · by_cases hzN:z∈N
        · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hzA,hzN⟩))
        · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨hzU,by simp [hzx,hzN]⟩))
    have hcard:=card_le_card hsub'
    have hins:=card_insert_le (s:=(nbr A y∩N)∪R) (a:=x)
    have huni:=card_union_le (s:=nbr A y∩N) (t:=R)
    change f y≤_ at hcard
    change δ≤f y at hfy
    omega
  have hτs:=sum_le_sum hτ
  rw [sum_const,nsmul_eq_mul,hNu] at hτs
  change δ*(δ-1-r)≤∑ y∈N∩U,(nbr A y∩N).card at hτs
  have hτs':(∑ y∈N∩U,(nbr A y∩N).card)≤∑ y∈N,(nbr A y∩N).card:=
    sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _=>Nat.zero_le _)
  have hb:=hbudget x hx
  change k+(∑ z∈N,(nbr A z∩N).card)≤2+h x+(∑ z∈N,h z)+δ at hb
  have hh:=bracket_negative (r:=r) hδ
  change δ<r*(δ-2)+δ*(δ-1-r) at hh
  omega
#print axioms no_U_when_low_excess
end ShapeReduction
