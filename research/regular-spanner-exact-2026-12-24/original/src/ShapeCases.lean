import CorePartition
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem inside_degree_sum (A:Fin n→Fin n→Bool) (W:Finset (Fin n))
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) :
    2*(insideEdges A W).card=∑ x∈W,(nbr A x∩W).card := by
  let B:=reindex A W
  have hh:=degreeSumEdges B (fun x y=>hs _ _) (fun x=>hl _)
  rw [show B=reindex A W from rfl,reindex_edges] at hh
  simp_rw [reindex_degree] at hh
  rw [sum_reindex W (fun x=>(nbr A x∩W).card)] at hh
  omega
#print axioms inside_degree_sum

theorem core_W_cost (A:Fin n→Fin n→Bool) (W U S D:Finset (Fin n))
    (h f:Fin n→ℕ) {a T w t s ex:ℕ}
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hUS:Disjoint U S) (hUSD:Disjoint (U∪S) D) (hpart:(U∪S)∪D=W)
    (hU:∀ x∈U,f x=0) (hS:∀ x∈S,f x=1) (hD:∀ x∈D,f x=2)
    (hdeg:∀ x∈W,(nbr A x∩W).card+f x=h x+2)
    (ha:a=S.card+2*D.card) (hT:T=∑ x∈W,h x)
    (hex:2*ex+2*s=T+a) (hw:w=t+ex) :
    2*(insideEdges A W).card=T+a+2*U.card-2*D.card ∧
    (D.card=0→s=t→(insideEdges A W).card=w+U.card) ∧
    (U.card=0→s=t+1→w+1=(insideEdges A W).card+D.card) := by
  have hsum:=sum_congr (s₁:=W) rfl (fun x hx=>hdeg x hx)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←hT,←inside_degree_sum A W hs hl] at hsum
  have hsumf:(∑ x∈W,f x)=a:=by
    rw [←hpart,sum_union hUSD,sum_union hUS]
    rw [sum_congr rfl hU,sum_congr rfl hS,sum_congr rfl hD]
    simp [ha,mul_comm]
  have hC:=congrArg Finset.card hpart
  rw [card_union_of_disjoint hUSD,card_union_of_disjoint hUS] at hC
  rw [hsumf] at hsum
  change 2*(insideEdges A W).card+a=T+W.card*2 at hsum
  refine ⟨by omega,?_,?_⟩
  · intro hD0 hst; omega
  · intro hU0 hst; omega
#print axioms core_W_cost
theorem shape_cases_numeric {n t k ρ s D U:ℕ}
    (hρ:1≤ρ) (hρk:ρ≤k) (hn:n=t*(k+1)+ρ)
    (hcount:n+D=s*(k+1)+U)
    (hs:s≤t+1) (hDU:0<D→U=0) :
    (D=0 ∧ s=t ∧ U=ρ) ∨ (s=t+1 ∧ D=k+1-ρ ∧ U=0) ∨
    (D=0 ∧ s<t ∧ k+1+ρ≤U) := by
  by_cases hd:0<D
  · have hu:=hDU hd
    have hst:s=t+1:=by
      by_contra! h
      have hh:s*(k+1)≤t*(k+1):=Nat.mul_le_mul_right _ (by omega)
      omega
    have he:(t+1)*(k+1)=t*(k+1)+(k+1):=by rw [Nat.add_mul,one_mul]
    rw [hst,he] at hcount
    exact Or.inr (Or.inl ⟨hst,by omega,hu⟩)
  · have hd':D=0:=by omega
    have hst:s≤t:=by
      by_contra! hh
      have hh':s=t+1:=by omega
      have he:(t+1)*(k+1)=t*(k+1)+(k+1):=by rw [Nat.add_mul,one_mul]
      rw [hh',he] at hcount
      omega
    by_cases he:s=t
    · rw [he] at hcount
      exact Or.inl ⟨hd',he,by omega⟩
    · have hlt:s<t:=by omega
      have hh:(s+1)*(k+1)≤t*(k+1):=Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul,one_mul] at hh
      exact Or.inr (Or.inr ⟨hd',hlt,by omega⟩)
#print axioms shape_cases_numeric
theorem original_shape_cases (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k t ρ:ℕ}
    (hk:5≤k) (ht:2≤t) (hρ:1≤ρ) (hρk:ρ≤k) (hn:n=t*(k+1)+ρ)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hcheap:t+((edgeSet A).card-n)≤k-3) :
    let W:=coreW A
    let I:Type:={x:Fin n // x∈supportSet A}
    let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
    let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
    let U:=W.filter (fun x=>f x=0)
    let D:=W.filter (fun x=>f x=2)
    let w:=t+((edgeSet A).card-n)
    (∀ x∈W,f x≤2) ∧
    ((D=∅ ∧ Fintype.card I=t ∧ U.card=ρ ∧ (insideEdges A W).card=w+ρ) ∨
      (Fintype.card I=t+1 ∧ D.card=k+1-ρ ∧ U=∅ ∧ w+ρ=k+(insideEdges A W).card) ∨
      (D=∅ ∧ Fintype.card I<t ∧ k+1+ρ≤U.card)) := by
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let E:=fun i:I=>insert i.val (supportLeaves A i.val)
  let a:=fun i:I=>(Z i).card
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let S:=W.filter (fun x=>f x=1)
  let D:=W.filter (fun x=>f x=2)
  let h:=fun x=>(nbr A x∩coreSet A).card-2
  let ex:=(edgeSet A).card-n
  let T:=∑ x∈W,h x
  let w:=t+ex
  let s:=Fintype.card I
  let aa:=∑ i:I,a i
  have htn:2*(k+1)≤t*(k+1):=Nat.mul_le_mul_right _ ht
  have hnlarge:k+1<n:=by omega
  obtain ⟨hinj,hsW,hWT,hT,hsind,hleaf,hpart⟩:=core_support_partition A Q (by omega : 2≤k) hs hl hAQ hQsym hQdeg hQloop hcover
  have hExt:=regular_support_partition W (fun i:I=>i.val) (fun i:I=>supportLeaves A i.val) A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i:I,E i⊆univ\W) ∧ (∀ i j:I,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i:I,(E i).card+a i=k+1) ∧ (∀ v∈W,∀ i:I,∀ x∈E i,Q v x↔A v i.val=true) at hExt
  obtain ⟨hE,hEd,hsize,hQE⟩:=hExt
  have hQext:∀ v∈W,∀ i:I,∀ y∈E i,Q v y↔v∈Z i:=by
    intro v hv i y hy
    rw [hQE v hv i y hy]; simp [Z,hv]
  have hcore:=core_W_degrees A Q (by omega : 2≤k) hnlarge hs hl hAQ hQsym hQdeg hQloop hcover hconn
  change (∀ i:I,2≤a i)∧(∀ x∈W,(nbr A x∩W).card+f x=h x+2)∧2*ex=T+(∑ i:I,(a i-2)) at hcore
  obtain ⟨ha,hdeg,hex⟩:=hcore
  have hbud:∀ x∈W,f x*(k-1)≤k+2*ex-T:=support_neighbour_budget W E Z Q a hEd hsize ha hQext hQdeg hex
  have hcap:∀ x∈W,f x≤2:=fun x hx=>no_triple_from_budget hk ht hcheap (hbud x hx)
  have hInc:=actual_support_incidence W Z E a (fun _=>filter_subset _ _) (fun _=>rfl) hE hEd hpart hsize hcap
  change W.card=aa+U.card-D.card∧2*D.card≤aa∧n+D.card=s*(k+1)+U.card∧Disjoint S D∧(U∪S)∪D=W at hInc
  obtain ⟨hWcard,hDcap,hcount,hSD,hpartW⟩:=hInc
  have hsumA:aa=(∑ i:I,(a i-2))+2*s:=by
    dsimp [aa,s]
    have he:∀ i:I,a i=(a i-2)+2:=by intro i; have hh:=ha i; omega
    rw [sum_congr rfl (fun i _=>he i),sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
    change (∑ i:I,(a i-2))+(Fintype.card I)*2=_
    rw [mul_comm (Fintype.card I) 2]
  have haUpper:aa≤2*ex+2*s:=by omega
  have hst:s≤t+1:=support_count_bound hk hρk hn hcheap haUpper hDcap hcount
  have hUW:U⊆W:=filter_subset _ _
  have hQW:∀ x∈U,∀ y,Q x y→y∈W:=by
    intro x hx y hq
    by_contra hy
    obtain ⟨i,hi⟩:=hpart y hy
    have hxZi: x∈Z i:=(hQext x (hUW hx) i y hi).mp hq
    have hh:0<f x:=card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hxZi⟩⟩
    have h0:f x=0:=(mem_filter.mp hx).2
    omega
  have hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y:=by
    intro x hx y hq
    rcases hcover x y hq with he|he|⟨z,_,hxz,hzy⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨z,hQW x hx z (hAQ x z hxz),hxz,hzy⟩)
  have hUdeg:∀ x∈U,(nbr A x∩W).card=h x+2:=by
    intro x hx
    have hh:=hdeg x (hUW hx)
    have h0:f x=0:=(mem_filter.mp hx).2
    omega
  have hdegUpper:∀ v∈W,(nbr A v∩W).card≤h v+1+indicator (v∈U):=by
    intro v hv
    have hh:=hdeg v hv
    by_cases hu:v∈U
    · simp [indicator,hu]; omega
    · have h0:f v≠0:=fun he=>hu (mem_filter.mpr ⟨hv,he⟩)
      simp [indicator,hu]; omega
  have hDU:0<D.card→U.card=0:=by
    intro hd
    obtain ⟨x,hx⟩:=card_pos.mp hd
    have hf:f x=2:=(mem_filter.mp hx).2
    have hb:=double_excess_from_budget hk (by omega : T≤2*ex) (by omega : 2≤f x) (hbud x (mem_filter.mp hx).1)
    have hsmall:T+8≤k:=by omega
    have hU0:=no_U_when_low_excess A Q W U h hk rfl hsmall hUW hs hl hQloop hQdeg hQW hQnear hdegUpper hUdeg
    rw [hU0,card_empty]
  have hsCase:=shape_cases_numeric hρ hρk hn hcount hst hDU
  have hUS:Disjoint U S:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h0:f x=0:=(mem_filter.mp hx).2
    have h1:f x=1:=(mem_filter.mp hy).2
    omega
  have hUSD:Disjoint (U∪S) D:=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h2:f x=2:=(mem_filter.mp hy).2
    rcases mem_union.mp hx with hx|hx
    · have h0:f x=0:=(mem_filter.mp hx).2; omega
    · have h1:f x=1:=(mem_filter.mp hx).2; omega
  have hWsum:=congrArg Finset.card hpartW
  rw [card_union_of_disjoint hUSD,card_union_of_disjoint hUS] at hWsum
  have haa:aa=S.card+2*D.card:=by omega
  have hex':2*ex+2*s=T+aa:=by omega
  have hcost:=core_W_cost A W U S D h f hs hl hUS hUSD hpartW
    (fun x hx=>(mem_filter.mp hx).2) (fun x hx=>(mem_filter.mp hx).2) (fun x hx=>(mem_filter.mp hx).2) hdeg haa rfl hex' (rfl : w=t+ex)
  change (∀ x∈W,f x≤2) ∧ ((D=∅ ∧ s=t ∧ U.card=ρ ∧ (insideEdges A W).card=w+ρ) ∨ (s=t+1 ∧ D.card=k+1-ρ ∧ U=∅ ∧ w+ρ=k+(insideEdges A W).card) ∨ (D=∅ ∧ s<t ∧ k+1+ρ≤U.card))
  refine ⟨hcap,?_⟩
  rcases hsCase with ⟨hd,hst,hu⟩|⟨hst,hd,hu⟩|⟨hd,hst,hu⟩
  · exact Or.inl ⟨card_eq_zero.mp hd,hst,hu,by rw [hcost.2.1 hd hst,hu]⟩
  · have hh:=hcost.2.2 hu hst
    exact Or.inr (Or.inl ⟨hst,hd,card_eq_zero.mp hu,by omega⟩)
  · exact Or.inr (Or.inr ⟨card_eq_zero.mp hd,hst,hu⟩)
#print axioms original_shape_cases
end ShapeReduction
