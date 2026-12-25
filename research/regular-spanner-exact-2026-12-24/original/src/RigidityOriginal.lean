import RigidityFinish
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem zero_slack_candidate_partner {A:Fin n→Fin n→Bool} {Q:Fin n→Fin n→Prop}
    {N R:Finset (Fin n)} {x v z:Fin n}
    (hV:(R.filter (Q x))⊆N.biUnion (fun y=>nbr A y∩R))
    (heq:(∑ y∈N,(nbr A y∩R).card)=(R.filter (Q x)).card)
    (hv:v∈N) (hz:z∈nbr A v∩R) : Q x z := by
  have hcard:=card_biUnion_le (s:=N) (t:=fun y=>nbr A y∩R)
  rw [heq] at hcard
  have he:=eq_of_subset_of_card_le hV hcard
  have hm:z∈N.biUnion (fun y=>nbr A y∩R):=mem_biUnion.mpr ⟨v,hv,hz⟩
  rw [←he] at hm
  exact (mem_filter.mp hm).2
#print axioms zero_slack_candidate_partner

theorem rigidity_no_positive_U (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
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
    (∀ x∈U,1≤h x)→U=∅ := by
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
  change (∀ x∈U,1≤h x)→U=∅
  intro hpos
  by_contra hUn
  obtain ⟨x,hx⟩:=nonempty_iff_ne_empty.mpr hUn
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
  let N:=nbr A x∩W
  let R:=W\insert x N
  let P:=N∩U
  let F:=fun y:Fin n=>nbr A y∩R
  let V:=R.filter (Q x)
  obtain ⟨v,hv,hvN0,hvzero⟩:=rigidity_good_vertex A Q W U h x (hUW hx) hx hs hl hAQ (hQloop x) (hQdeg x) (hQW x hx) (hQnear x hx) hdeg' hTle hsmall hk
  have hzFrame:=good_vertex_zero_slack A Q W U h x v hx hUW hpos hs hl hAQ hQloop hQdeg hQW hQnear hdeg' hTle hsmall hk hv hvN0 hvzero
  change T=2*ex ∧ P.card=1 ∧ (∑ y∈N,(F y).card)=V.card ∧ ∃ z∈F v,z∉U∧z∈W∧h z=0∧A x z=false at hzFrame
  obtain ⟨hTeq,_,hFeq,z,hz,hzU,hzW,hzh,hAxz⟩:=hzFrame
  have hEzero:∀ i:I,a i=2:=by
    intro i
    have hh: a i-2≤∑ l:I,(a l-2):=single_le_sum (f:=fun l:I=>a l-2) (fun _ _=>Nat.zero_le _) (mem_univ i)
    have h2:=ha i
    omega
  have hfz:0<f z:=by
    by_contra! h0
    have he:f z=0:=by omega
    exact hzU (mem_filter.mpr ⟨hzW,he⟩)
  obtain ⟨i,hi⟩:=card_pos.mp hfz
  have hzA:A z i.val=true:=(mem_filter.mp (mem_filter.mp hi).2).2
  have hEv:E i⊆univ.filter (Q z):=fun y hy=>mem_filter.mpr ⟨mem_univ _,(hQE z hzW i y hy).mpr hzA⟩
  have hvW:v∈W:=hUW (mem_inter.mp hv).2
  have hAvz:A v z=true:=(mem_filter.mp (mem_inter.mp hz).1).2
  have hQzv:Q z v:=hAQ z v (by rwa [hs])
  have hvE:v∉E i:=fun he=>(mem_sdiff.mp (hE i he)).2 hvW
  have hsub:insert v (E i)⊆univ.filter (Q z):=by
    intro y hy
    rcases mem_insert.mp hy with he|hy
    · exact mem_filter.mpr ⟨mem_univ _,he.symm ▸ hQzv⟩
    · exact hEv hy
  have hcard:(insert v (E i)).card=k:=by
    rw [card_insert_of_notMem hvE]
    have hh:=hsize i
    have ha2:=hEzero i
    omega
  have hQeq:univ.filter (Q z)=insert v (E i):=(eq_of_subset_of_card_le hsub (by rw [hQdeg,hcard])).symm
  have hslack:=rigidity_local_slack A Q W U h x (hUW hx) hx hs hl hAQ (hQloop x) (hQdeg x) (hQW x hx) (hQnear x hx) hdeg' hTle hsmall hk
  have hq:=zero_slack_candidate_partner hslack.1 hFeq (mem_inter.mp hv).1 hz
  have hxQ:x∈univ.filter (Q z):=mem_filter.mpr ⟨mem_univ _,(hQsym x z).mp hq⟩
  rw [hQeq] at hxQ
  rcases mem_insert.mp hxQ with he|he
  · have hxN:x∉N:=by simp [N,nbr,hl]
    exact hxN (he.symm ▸ (mem_inter.mp hv).1)
  · exact (mem_sdiff.mp (hE i he)).2 (hUW hx)
#print axioms rigidity_no_positive_U
theorem degree_two_low_excess_budget (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (u z w:Fin n) {k ex:ℕ}
    (hu:u∈U) (hUW:U⊆W) (h0:h u=0)
    (hz:z∈W) (hw:w∈W) (hne:z≠w)
    (hN:nbr A u∩W={z,w})
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (_hAQ:∀ x y,A x y=true→Q x y)
    (hQloop:¬Q u u) (hQdeg:(univ.filter (Q u)).card=k)
    (hQW:∀ y,Q u y→y∈W) (hQnear:∀ y,Q u y→stripNear A W u y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U))
    (hex:(∑ y∈W,h y)≤2*ex) (hsmall:2*ex≤k-3) (hk:5≤k) :
    A z w=false ∧ k≤h z+h w+4 ∧ h z+h w+4≤k+1 ∧
    (∑ y∈W\{z,w},h y)+h z+h w≤2*ex ∧
    indicator (z∉U)+indicator (w∉U)+k≤h z+h w+4 := by
  have hNz:z∈nbr A u∩W:=by rw [hN]; simp
  have hNw:w∈nbr A u∩W:=by rw [hN]; simp
  have hune:∀ y∈nbr A u∩W,y≠u:=by intro y hy he; subst y; simp [nbr,hl] at hy
  have hPairW:({z,w}:Finset (Fin n))⊆W:=by intro y hy; simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl|rfl <;> assumption
  let B:Finset (Fin n):={z,w}
  have hpart:B∪(W\B)=W:=union_sdiff_of_subset hPairW
  have hdis:Disjoint B (W\B):=by apply Finset.disjoint_left.mpr; intro y hy hy'; exact (mem_sdiff.mp hy').2 hy
  have hts:=congrArg (fun X:Finset (Fin n)=>∑ y∈X,h y) hpart
  rw [sum_union hdis] at hts
  change (∑ y∈({z,w}:Finset (Fin n)),h y)+(∑ y∈W\{z,w},h y)=∑ y∈W,h y at hts
  rw [sum_pair hne] at hts
  have hdeg' :∀ y∈W,(nbr A y∩W).card≤h y+1+indicator (y∈U):=fun y hy=>le_of_eq (hdeg y hy)
  have hUdeg:(nbr A u∩W).card=h u+2:=by rw [hdeg u (hUW hu)]; simp [indicator,hu]
  have hb:=U_overlap_budget A Q W U h u (hUW hu) hu hs hl hQloop hQdeg hQW hQnear hdeg' hUdeg
  dsimp only at hb
  rw [hN,h0,sum_pair hne,sum_pair hne] at hb
  have hZ: indicator (A z w=true)≤(nbr A z∩({z,w}:Finset (Fin n))).card:=by
    by_cases hA:A z w=true
    · have hp:0<(nbr A z∩({z,w}:Finset (Fin n))).card:=card_pos.mpr ⟨w,by simp [nbr,hA]⟩
      simpa [indicator,hA] using hp
    · simp [indicator,hA]
  have hW: indicator (A z w=true)≤(nbr A w∩({z,w}:Finset (Fin n))).card:=by
    by_cases hA:A z w=true
    · have hp:0<(nbr A w∩({z,w}:Finset (Fin n))).card:=card_pos.mpr ⟨z,by simp [nbr,hs w z,hA]⟩
      simpa [indicator,hA] using hp
    · simp [indicator,hA]
  have hP:(({z,w}:Finset (Fin n))∩U).card+indicator (z∉U)+indicator (w∉U)=2:=by
    by_cases hzU:z∈U <;> by_cases hwU:w∈U <;> simp [indicator,hzU,hwU,inter_comm,hne]
  have hPcap:(({z,w}:Finset (Fin n))∩U).card≤2:=by
    have hh:=card_le_card (inter_subset_left : ({z,w}:Finset (Fin n))∩U⊆{z,w})
    rw [card_pair hne] at hh
    exact hh
  have hAzw:A z w=false:=by
    by_contra! hBad
    have hA:A z w=true:=by cases he:A z w <;> simp_all
    have hZ1:1≤(nbr A z∩({z,w}:Finset (Fin n))).card:=by simpa only [indicator,hA,ite_true] using hZ
    have hW1:1≤(nbr A w∩({z,w}:Finset (Fin n))).card:=by simpa only [indicator,hA,ite_true] using hW
    omega
  refine ⟨hAzw,by omega,by omega,by omega,by omega⟩
#print axioms degree_two_low_excess_budget
end ShapeReduction
