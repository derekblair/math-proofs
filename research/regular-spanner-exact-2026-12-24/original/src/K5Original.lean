import K5Finish
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem Q_regular_parity (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hs:∀ x y,Q x y↔Q y x) (hl:∀ x,¬Q x x)
    (hQ:∀ x,(univ.filter (Q x)).card=k) : (n*k)%2=0 := by
  let A:Fin n→Fin n→Bool:=fun x y=>decide (Q x y)
  have hsym:∀ x y,A x y=A y x:=by intro x y; simp [A,hs]
  have hloop:∀ x,A x x=false:=by simp [A,hl]
  have hdeg:∀ x,GraphClassRows.d A x=k:=by
    intro x
    rw [←nbr_card]
    have he:nbr A x=univ.filter (Q x):=by ext y; simp [nbr,A]
    rw [he,hQ]
  have hh:=degreeSumEdges A hsym hloop
  simp_rw [hdeg] at hh
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  change n*k=2*(edgeSet A).card at hh
  omega
#print axioms Q_regular_parity
theorem connected_regularity_rigidity_k5
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:k=5) (hn:k+1<n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hsmall:2*((edgeSet A).card-n)≤k-3) :
    (k+1)∣n := by
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let E:=fun i:I=>insert i.val (supportLeaves A i.val)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let a:=fun i:I=>(Z i).card
  let h:=fun x=>(nbr A x∩coreSet A).card-2
  let T:=∑ x∈W,h x
  let ex:=(edgeSet A).card-n
  obtain ⟨hinj,hsW,hWT,hT,hsind,hleaf,hpart⟩:=core_support_partition A Q (by omega : 2≤k) hs hl hAQ hQsym hQdeg hQloop hcover
  have hExt:=regular_support_partition W (fun i:I=>i.val) (fun i:I=>supportLeaves A i.val) A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i:I,E i⊆univ\W) ∧ (∀ i j:I,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i:I,(E i).card+a i=k+1) ∧ (∀ v∈W,∀ i:I,∀ x∈E i,Q v x↔A v i.val=true) at hExt
  obtain ⟨hE,_,hsize,hQE⟩:=hExt
  have hcore:=core_W_degrees A Q (by omega : 2≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn
  change (∀ i:I,2≤a i)∧(∀ x∈W,(nbr A x∩W).card+f x=h x+2)∧2*ex=T+(∑ i:I,(a i-2)) at hcore
  obtain ⟨ha,hdeg,hex⟩:=hcore
  have hTle:T≤2*ex:=by omega
  have hUW:U⊆W:=filter_subset _ _
  have hcap:∀ x∈W,f x≤1:=(low_excess_core_partition A Q (by omega : 5≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall).1
  have hQW:∀ x∈U,∀ y,Q x y→y∈W:=by
    intro x hx y hq
    by_contra hy
    obtain ⟨i,hi⟩:=hpart y hy
    have hA:A x i.val=true:=(hQE x (hUW hx) i y hi).mp hq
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
  have hdeg':∀ v∈W,(nbr A v∩W).card=h v+1+indicator (v∈U):=by
    intro v hv
    have hh:=hdeg v hv
    by_cases hu:v∈U
    · have h0:f v=0:=(mem_filter.mp hu).2
      simp [indicator,hu]; omega
    · have h1:f v=1:=by have h0:f v≠0:=fun he=>hu (mem_filter.mpr ⟨hv,he⟩); have hc:=hcap v hv; omega
      simp [indicator,hu]; omega
  by_cases hpos:∀ x∈U,1≤h x
  · have hU:U=∅:=rigidity_no_positive_U A Q (by omega : 5≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall hpos
    exact (low_excess_core_partition A Q (by omega : 5≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall).2.2 hU
  have hU0:∃ u∈U,h u=0:=by
    push Not at hpos
    obtain ⟨u,hu,hh⟩:=hpos
    exact ⟨u,hu,by omega⟩
  obtain ⟨u,hu,h0⟩:=hU0
  have hUcard:(nbr A u∩W).card=2:=by rw [hdeg' u (hUW hu),h0]; simp [indicator,hu]
  obtain ⟨z,w,hzw,hN⟩:=card_eq_two.mp hUcard
  have hUdeg:∀ x∈U,h x=0→∀ y∈nbr A x∩W,y∈U:=fun x hx h0=>(original_degree_two_reduction A Q (by omega : 5≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall x hx h0).2
  have hzU:z∈U:=hUdeg u hu h0 z (by rw [hN]; simp)
  have hwU:w∈U:=hUdeg u hu h0 w (by rw [hN]; simp)
  have hBud:=degree_two_low_excess_budget A Q W U h u z w hu hUW h0 (hUW hzU) (hUW hwU) hzw hN hs hl hAQ (hQloop u) (hQdeg u) (hQW u hu) (hQnear u hu) hdeg' hTle hsmall (by omega)
  obtain ⟨hAzw,hbase,_,_,_⟩:=hBud
  have hQ5:∀ x,(univ.filter (Q x)).card=5:=by rw [←hk]; exact hQdeg
  have hT2:T≤2:=by change 2*ex≤k-3 at hsmall; omega
  have hHubs:∃ a∈U,∃ b∈U,a≠b∧A a b=false∧h a=1∧h b=1∧(∀ q∈W,q≠a→q≠b→h q=0):=by
    by_cases hle:h z≤h w
    · exact k5_two_hubs A Q W U h u z w hUW hu hzU hwU h0 hzw hAzw hN hle (by omega) hs hl hQloop hQ5 hQW hQnear hdeg' hT2
    · exact k5_two_hubs A Q W U h u w z hUW hu hwU hzU h0 hzw.symm (by rwa [hs]) (by rw [hN,pair_comm]) (by omega) (by omega) hs hl hQloop hQ5 hQW hQnear hdeg' hT2
  obtain ⟨v,hv,w',hw',hvw,hAvw,hv1,hw1,hRest⟩:=hHubs
  have hpairNo:∀ x∈U\({v,w'}:Finset (Fin n)),∀ y∈nbr A x∩W,∀ z∈nbr A x∩W,y≠z→A y z=false:=by
    intro x hx y hy z hz hyz
    have hxU:x∈U:=(mem_sdiff.mp hx).1
    have hxW:=hUW hxU
    have hxv:x≠v:=fun he=>(mem_sdiff.mp hx).2 (he.symm ▸ mem_insert_self v {w'})
    have hxw:x≠w':=fun he=>(mem_sdiff.mp hx).2 (he.symm ▸ mem_insert_of_mem (mem_singleton_self w'))
    have hx0:=hRest x hxW hxv hxw
    have hcard:(nbr A x∩W).card=2:=by rw [hdeg' x hxW,hx0]; simp [indicator,hxU]
    have hsub:({y,z}:Finset (Fin n))⊆nbr A x∩W:=by intro q hq; simp only [mem_insert,mem_singleton] at hq; rcases hq with rfl|rfl <;> assumption
    have he: nbr A x∩W={y,z}:=(eq_of_subset_of_card_le hsub (by rw [card_pair hyz,hcard])).symm
    exact (degree_two_low_excess_budget A Q W U h x y z hxU hUW hx0 (mem_inter.mp hy).2 (mem_inter.mp hz).2 hyz he hs hl hAQ (hQloop x) (hQdeg x) (hQW x hxU) (hQnear x hxU) hdeg' hTle hsmall (by omega)).1
  have hCount: n=Fintype.card I*(k+1)+U.card:=(low_excess_core_partition A Q (by omega : 5≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall).2.1
  have hpar:=Q_regular_parity Q hQsym hQloop hQ5
  have hUeven:U.card%2=0:=by
    change n*5%2=0 at hpar
    rw [hk] at hCount
    norm_num at hCount
    omega
  have hU6:=k5_port_count_finish A Q W U h v w' hUW hv hw' hvw hAvw hv1 hw1 hRest hs hl hAQ hQsym hQloop hQ5 hQW hQnear hdeg' hpairNo hUeven
  rw [hk]
  refine ⟨Fintype.card I+1,?_⟩
  rw [hk,hU6] at hCount
  omega
#print axioms connected_regularity_rigidity_k5
theorem connected_regular_rigidity
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hn:1≤n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hsmall:2*((edgeSet A).card-n)≤k-3) : (k+1)∣n := by
  by_cases he:6≤k
  · exact connected_regularity_rigidity_ge6 A Q he hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall
  · have hk5:k=5:=by omega
    have hnmin:k+1≤n:=by
      let x:Fin n:=⟨0,by omega⟩
      have hc:=card_le_card (subset_univ (insert x (univ.filter (Q x))))
      rw [card_insert_of_notMem (by simp [hQloop]),hQdeg,card_univ,Fintype.card_fin] at hc
      omega
    by_cases he:n=k+1
    · rw [he]
    · exact connected_regularity_rigidity_k5 A Q hk5 (by omega) hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall
#print axioms connected_regular_rigidity

theorem connected_nonzero_residue_cost
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k t ρ:ℕ}
    (hk:5≤k) (ht:1≤t) (hρ:1≤ρ) (hρk:ρ≤k) (hn:n=t*(k+1)+ρ)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    n≤(edgeSet A).card ∧ 2*(t+((edgeSet A).card-n))≥k := by
  have hmul:=Nat.mul_le_mul_right (k+1) ht
  have hnlarge:k+1<n:=by omega
  have hE: n≤(edgeSet A).card:=(core_degree_excess A Q (by omega : 2≤k) hnlarge hs hl hAQ hQsym hQdeg hQloop hcover hconn).1
  have hnon:¬(k+1)∣n:=by
    rw [Nat.dvd_iff_mod_eq_zero,hn,mul_comm t (k+1),Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : ρ<k+1)]
    omega
  have hlow: k-2≤2*((edgeSet A).card-n):=by
    by_contra! he
    exact hnon (connected_regular_rigidity A Q hk (by omega) hs hl hAQ hQsym hQdeg hQloop hcover hconn (by omega))
  exact ⟨hE,by omega⟩
#print axioms connected_nonzero_residue_cost
end ShapeReduction
