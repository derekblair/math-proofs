import DegreeTwoNoSupport
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem degree_two_coloured_contradiction
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) (W U:Finset (Fin n))
    (h:Fin n→ℕ) (u z w:Fin n) {k:ℕ}
    (hk:5≤k) (hUW:U⊆W) (hu:u∈U) (hzW:z∈W) (hzU:z∉U) (hw:w∈U)
    (hne:z≠w) (hN:nbr A u∩W={z,w}) (hzw:A z w=false)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQloop:∀ x,¬Q x x) (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQW:∀ x∈U,∀ y,Q x y→y∈W) (hQnear:∀ x∈U,∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U))
    (hcol:∀ y∈W,y∉U→(W.filter (Q y)).card=1)
    (hpair:h z+h w+3=k)
    (hzero:∀ y∈W,y≠z→y≠w→h y=0) :
    False := by
  have huW:=hUW hu
  have hwW:=hUW hw
  have hnz:z∈nbr A u∩W:=by rw [hN]; simp
  have hnw:w∈nbr A u∩W:=by rw [hN]; simp
  have hzu:A z u=true:=by rw [hs]; exact (mem_filter.mp (mem_inter.mp hnz).1).2
  have hwu:A w u=true:=by rw [hs]; exact (mem_filter.mp (mem_inter.mp hnw).1).2
  have huz:u≠z:=fun he=>hzU (he ▸ hu)
  have huw:u≠w:=by intro he; subst w; rw [hl] at hwu; contradiction
  have hQz:W.filter (Q z)={u}:=by
    have hsub:({u}:Finset (Fin n))⊆W.filter (Q z):=by intro x hx; rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨huW,hAQ z u hzu⟩
    exact (eq_of_subset_of_card_le hsub (by rw [card_singleton,hcol z hzW hzU])).symm
  have hNz:nbr A z∩W={u}:=by
    ext y
    constructor
    · intro hy
      have hh:y∈W.filter (Q z):=mem_filter.mpr ⟨(mem_inter.mp hy).2,hAQ z y (mem_filter.mp (mem_inter.mp hy).1).2⟩
      rwa [hQz] at hh
    · intro hy; rw [mem_singleton.mp hy]; simp [nbr,hzu,huW]
  have hzd:=hdeg z hzW
  rw [hNz,card_singleton] at hzd
  simp [indicator,hzU] at hzd
  have hz0:h z=0:=by omega
  let N:=nbr A w∩W
  have hNsize:N.card=k-1:=by
    have hh:=hdeg w hwW
    simp [indicator,hw] at hh
    change N.card=h w+2 at hh
    omega
  have huN:u∈N:=by simp [N,nbr,hwu,huW]
  have hwN:w∉N:=by simp [N,nbr,hl]
  have hzN:z∉N:=by simp [N,nbr,hs w z,hzw]
  let B:=insert z (insert w (N.erase u))
  have hBcard:B.card=k:=by
    dsimp [B]
    rw [card_insert_of_notMem (by simp [hne,hzN]),card_insert_of_notMem (by simp [hwN]),card_erase_of_mem huN,hNsize]
    omega
  have hQusub:univ.filter (Q u)⊆B:=by
    intro y hy
    have hq:Q u y:=(mem_filter.mp hy).2
    have hyW:=hQW u hu y hq
    have hyne:y≠u:=fun he=>hQloop u (he ▸ hq)
    rcases hQnear u hu y hq with he|he|⟨v,hvW,huv,hvy⟩
    · exact (hyne he.symm).elim
    · have hyN:y∈nbr A u∩W:=by simp [nbr,he,hyW]
      rw [hN] at hyN
      rcases mem_insert.mp hyN with he|he
      · exact he.symm ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp he)))
    · have hvN:v∈nbr A u∩W:=by simp [nbr,huv,hvW]
      rw [hN] at hvN
      rcases mem_insert.mp hvN with he|he
      · subst v
        have hh:y∈nbr A z∩W:=by simp [nbr,hvy,hyW]
        rw [hNz,mem_singleton] at hh
        exact (hyne hh).elim
      · have hvw:v=w:=mem_singleton.mp he
        subst v
        exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hyne,by simp [N,nbr,hvy,hyW]⟩))
  have hQuseq:univ.filter (Q u)=B:=eq_of_subset_of_card_le hQusub (by rw [hQdeg,hBcard])
  have hQue:∀ y∈N,y≠u→Q u y:=by
    intro y hy hyu
    have hyB:y∈B:=mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hyu,hy⟩))
    rw [←hQuseq] at hyB
    exact (mem_filter.mp hyB).2
  have hNQ:N⊆univ.filter (Q w):=fun y hy=>mem_filter.mpr ⟨mem_univ _,hAQ w y (mem_filter.mp (mem_inter.mp hy).1).2⟩
  have hTne:((univ.filter (Q w))\N).Nonempty:=by
    apply card_pos.mp
    rw [card_sdiff_of_subset hNQ,hQdeg,hNsize]
    omega
  obtain ⟨t,ht⟩:=hTne
  have hQwt:Q w t:=(mem_filter.mp (mem_sdiff.mp ht).1).2
  have htN:t∉N:=(mem_sdiff.mp ht).2
  have htW:=hQW w hw t hQwt
  have htw:t≠w:=fun he=>hQloop w (he ▸ hQwt)
  have htu:t≠u:=fun he=>htN (he.symm ▸ huN)
  have htz:t≠z:=by
    intro he
    have hh:w∈W.filter (Q z):=mem_filter.mpr ⟨hwW,(hQsym w z).mp (he ▸ hQwt)⟩
    rw [hQz,mem_singleton] at hh
    exact huw hh.symm
  have htwA:A w t=false:=by
    by_contra! hBad
    have hA:A w t=true:=by cases he:A w t <;> simp_all
    exact htN (by simp [N,nbr,hA,htW])
  have hPath:∃ y∈N,A y t=true:=by
    rcases hQnear w hw t hQwt with he|he|⟨y,hyW,hwy,hyt⟩
    · exact (htw he.symm).elim
    · rw [htwA] at he; contradiction
    · exact ⟨y,by simp [N,nbr,hwy,hyW],hyt⟩
  obtain ⟨y,hy,hyt⟩:=hPath
  have hyW:y∈W:=(mem_inter.mp hy).2
  have hyw:y≠w:=fun he=>hwN (he ▸ hy)
  have hyz:y≠z:=fun he=>hzN (he ▸ hy)
  have hyu:y≠u:=by
    intro he
    have hh:t∈nbr A u∩W:=by simp [nbr,←he,hyt,htW]
    rw [hN,mem_insert,mem_singleton] at hh
    exact hh.elim htz htw
  have hQyu:Q y u:=(hQsym u y).mp (hQue y hy hyu)
  have hQyw:Q y w:=hAQ y w (by rw [hs]; exact (mem_filter.mp (mem_inter.mp hy).1).2)
  have hyU:y∈U:=by
    by_contra hh
    have hsub:({u,w}:Finset (Fin n))⊆W.filter (Q y):=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with he|he
      · subst x; exact mem_filter.mpr ⟨huW,hQyu⟩
      · subst x; exact mem_filter.mpr ⟨hwW,hQyw⟩
    have hc:=card_le_card hsub
    rw [card_pair huw,hcol y hyW hh] at hc
    omega
  have htU:t∈U:=by
    by_contra hh
    have hsub:({w,y}:Finset (Fin n))⊆W.filter (Q t):=by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with he|he
      · subst x; exact mem_filter.mpr ⟨hwW,(hQsym w t).mp hQwt⟩
      · subst x; exact mem_filter.mpr ⟨hyW,hAQ t y (by rwa [hs])⟩
    have hc:=card_le_card hsub
    rw [card_pair hyw.symm,hcol t htW hh] at hc
    omega
  have htdeg:(nbr A t∩W).card=2:=by rw [hdeg t htW,hzero t htW htz htw]; simp [indicator,htU]
  have htNeed:=ShapeANoHub.W_neighbour_sum A Q W t htW hs hl (hQloop t) (hQdeg t) (hQW t htU) (hQnear t htU)
  have hnb:∀ q∈nbr A t∩W,(nbr A q∩W).card≤2:=by
    intro q hq
    have hqW:q∈W:=(mem_inter.mp hq).2
    have hqA:A t q=true:=(mem_filter.mp (mem_inter.mp hq).1).2
    have hqw:q≠w:=by intro he; subst q; rw [hs,htwA] at hqA; contradiction
    have hqz:q≠z:=by
      intro he; subst q
      have hh:t∈nbr A z∩W:=by simp [nbr,hs z t,hqA,htW]
      rw [hNz,mem_singleton] at hh
      exact htu hh
    have hh:=hdeg q hqW
    rw [hzero q hqW hqz hqw] at hh
    by_cases h:q∈U <;> simp [indicator,h] at hh <;> omega
  have hsum:=sum_le_sum hnb
  rw [sum_const,nsmul_eq_mul,htdeg] at hsum
  omega
#print axioms degree_two_coloured_contradiction
theorem original_degree_two_reduction
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:5≤k) (hn:k+1<n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hsmall:2*((edgeSet A).card-n)≤k-3) :
    let W:=coreW A
    let I:Type:={x:Fin n // x∈supportSet A}
    let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
    let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
    let U:=W.filter (fun x=>f x=0)
    let h:=fun x=>(nbr A x∩coreSet A).card-2
    ∀ u∈U,h u=0→k=5∧∀ y∈nbr A u∩W,y∈U := by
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
  change ∀ u∈U,h u=0→k=5∧∀ y∈nbr A u∩W,y∈U
  intro u hu h0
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
  have hcap:∀ x∈W,f x≤1:=(low_excess_core_partition A Q hk hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall).1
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
  have hUcard:(nbr A u∩W).card=2:=by rw [hdeg' u (hUW hu),h0]; simp [indicator,hu]
  obtain ⟨z,w,hzw,hN⟩:=card_eq_two.mp hUcard
  have hzW:z∈W:=(mem_inter.mp (show z∈nbr A u∩W by rw [hN]; simp)).2
  have hwW:w∈W:=(mem_inter.mp (show w∈nbr A u∩W by rw [hN]; simp)).2
  have hBud:=degree_two_low_excess_budget A Q W U h u z w hu hUW h0 hzW hwW hzw hN hs hl hAQ (hQloop u) (hQdeg u) (hQW u hu) (hQnear u hu) hdeg' hTle hsmall hk
  obtain ⟨hAzw,hbase,hupper,hrest,hcolB⟩:=hBud
  have hcolor:∀ x y:Fin n,x∈W→y∈W→x≠y→nbr A u∩W={x,y}→A x y=false→x∉U→False:=by
    intro x y hxW hyW hxy hNx hAxy hxU
    have hb:=degree_two_low_excess_budget A Q W U h u x y hu hUW h0 hxW hyW hxy hNx hs hl hAQ (hQloop u) (hQdeg u) (hQW u hu) (hQnear u hu) hdeg' hTle hsmall hk
    obtain ⟨_,_,hhi,hrest,hcb⟩:=hb
    have hyU:y∈U:=by
      by_contra hy'
      simp [indicator,hxU,hy'] at hcb
      omega
    simp [indicator,hxU,hyU] at hcb
    have hpair:h x+h y+3=k:=by omega
    have hTge:h x+h y≤T:=by
      have he:({x,y}:Finset (Fin n))⊆W:=by intro q hq; simp only [mem_insert,mem_singleton] at hq; rcases hq with rfl|rfl <;> assumption
      have hh:=sum_le_sum_of_subset_of_nonneg he (f:=h) (fun _ _ _=>Nat.zero_le _)
      rw [sum_pair hxy] at hh
      exact hh
    have hT0:T=2*ex:=by change 2*ex≤k-3 at hsmall; omega
    have hzero:∀ q∈W,q≠x→q≠y→h q=0:=by
      intro q hq hqx hqy
      have hmem:q∈W\({x,y}:Finset (Fin n)):=mem_sdiff.mpr ⟨hq,by simp [hqx,hqy]⟩
      have hh:=single_le_sum (f:=h) (fun _ _=>Nat.zero_le _) hmem
      omega
    have ha2:∀ i:I,a i=2:=by
      intro i
      have hh:=single_le_sum (f:=fun i:I=>a i-2) (fun _ _=>Nat.zero_le _) (mem_univ i)
      have he:=ha i; omega
    have hcol:∀ v∈W,v∉U→(W.filter (Q v)).card=1:=by
      intro v hv hvU
      have hf:f v≠0:=fun he=>hvU (mem_filter.mpr ⟨hv,he⟩)
      obtain ⟨i,hi⟩:=card_pos.mp (show 0<f v by omega)
      have hAv:A v i.val=true:=(mem_filter.mp (mem_filter.mp hi).2).2
      have hEsub:E i⊆univ.filter (Q v):=fun z hz=>mem_filter.mpr ⟨mem_univ _,(hQE v hv i z hz).mpr hAv⟩
      have hWsub:W.filter (Q v)⊆univ.filter (Q v):=fun z hz=>mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
      have hdis:Disjoint (E i) (W.filter (Q v)):=by apply Finset.disjoint_left.mpr; intro z hz hz'; exact (mem_sdiff.mp (hE i hz)).2 (mem_filter.mp hz').1
      have hc:=card_le_card (union_subset hEsub hWsub)
      rw [card_union_of_disjoint hdis,hQdeg] at hc
      have hs:=hsize i
      have ha:=ha2 i
      have hdegV:=hdeg' v hv; simp [indicator,hvU] at hdegV
      have hNsub:nbr A v∩W⊆W.filter (Q v):=fun z hz=>mem_filter.mpr ⟨(mem_inter.mp hz).2,hAQ v z (mem_filter.mp (mem_inter.mp hz).1).2⟩
      have hNcard:=card_le_card hNsub
      omega
    exact degree_two_coloured_contradiction A Q W U h u x y hk hUW hu hxW hxU hyU hxy hNx hAxy hs hl hAQ hQsym hQloop hQdeg hQW hQnear hdeg' hcol hpair hzero
  have hzU:z∈U:=by by_contra hh; exact hcolor z w hzW hwW hzw hN hAzw hh
  have hwU:w∈U:=by by_contra hh; exact hcolor w z hwW hzW hzw.symm (by rw [hN,pair_comm]) (by rwa [hs]) hh
  have hk5:k=5:=by
    by_contra hh
    have hk6:6≤k:=by omega
    by_cases hle:h z≤h w
    · exact degree_two_no_support_contradiction A Q W U h u z w hk6 hUW hu hzU hwU h0 hle hzw hN hAzw hs hl hAQ hQloop hQdeg hQW hQnear hdeg' hTle hsmall hbase
    · exact degree_two_no_support_contradiction A Q W U h u w z hk6 hUW hu hwU hzU h0 (by omega) hzw.symm (by rw [hN,pair_comm]) (by rwa [hs]) hs hl hAQ hQloop hQdeg hQW hQnear hdeg' hTle hsmall (by omega)
  refine ⟨hk5,?_⟩
  intro y hy
  rw [hN,mem_insert,mem_singleton] at hy
  rcases hy with he|he
  · exact he.symm ▸ hzU
  · exact he.symm ▸ hwU
#print axioms original_degree_two_reduction
theorem connected_regularity_rigidity_ge6
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:6≤k) (hn:1≤n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hsmall:2*((edgeSet A).card-n)≤k-3) : (k+1)∣n := by
  have hnmin:k+1≤n:=by
    let x:Fin n:=⟨0,by omega⟩
    have hsub:insert x (univ.filter (Q x))⊆univ:=subset_univ _
    have hc:=card_le_card hsub
    rw [card_insert_of_notMem (by simp [hQloop]),hQdeg,card_univ,Fintype.card_fin] at hc
    omega
  by_cases he:n=k+1
  · rw [he]
  · have hnlarge:k+1<n:=by omega
    let W:=coreW A
    let I:Type:={x:Fin n // x∈supportSet A}
    let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
    let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
    let U:=W.filter (fun x=>f x=0)
    let h:=fun x=>(nbr A x∩coreSet A).card-2
    have hpos:∀ x∈U,1≤h x:=by
      intro x hx
      by_contra! hh
      have h0:h x=0:=by omega
      have h5:=(original_degree_two_reduction A Q (by omega : 5≤k) hnlarge hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall x hx h0).1
      omega
    have hU:U=∅:=rigidity_no_positive_U A Q (by omega : 5≤k) hnlarge hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall hpos
    exact (low_excess_core_partition A Q (by omega : 5≤k) hnlarge hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall).2.2 hU
#print axioms connected_regularity_rigidity_ge6
end ShapeReduction
