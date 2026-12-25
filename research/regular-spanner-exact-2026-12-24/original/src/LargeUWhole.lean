import SmallHubFinish
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem W_degree_original (A:Fin n→Fin n→Bool) (x:Fin n)
    (hs:∀ x y,A x y=A y x) (hx:x∈coreW A):
    nbr A x⊆coreSet A := by
  intro y hy
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hyL
  exact (mem_sdiff.mp hx).2 (leaf_adj_support hs hyL (mem_filter.mp hy).2)
#print axioms W_degree_original

theorem original_large_U_bound (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k t r:ℕ}
    (hk:5≤k) (ht:2≤t) (hr:1≤r) (hn:k+1<n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    let W:=coreW A
    let I:Type:={x:Fin n // x∈supportSet A}
    let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
    let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
    let U:=W.filter (fun x=>f x=0)
    let D:=W.filter (fun x=>f x=2)
    let ex:=(edgeSet A).card-n
    U.card=k+1+r→(∀ x∈W,f x≤2)→D=∅→
    2*k-8≤2*ex ∨ (r=1∧2*k-10≤2*ex) ∨ k≤t+ex := by
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let E:=fun i:I=>insert i.val (supportLeaves A i.val)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let D:=W.filter (fun x=>f x=2)
  let h:=fun x=>(nbr A x∩coreSet A).card-2
  let a:=fun i:I=>(Z i).card
  let T:=∑ x∈W,h x
  let ex:=(edgeSet A).card-n
  change U.card=k+1+r→(∀ x∈W,f x≤2)→D=∅→2*k-8≤2*ex∨(r=1∧2*k-10≤2*ex)∨k≤t+ex
  intro hU hcap hD
  obtain ⟨hinj,hsW,hWT,hT,hsind,hleaf,hpart⟩:=core_support_partition A Q (by omega : 2≤k) hs hl hAQ hQsym hQdeg hQloop hcover
  have hExt:=regular_support_partition W (fun i:I=>i.val) (fun i:I=>supportLeaves A i.val) A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i:I,E i⊆univ\W) ∧ (∀ i j:I,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i:I,(E i).card+a i=k+1) ∧ (∀ v∈W,∀ i:I,∀ x∈E i,Q v x↔A v i.val=true) at hExt
  obtain ⟨hE,hEd,hsize,hQE⟩:=hExt
  have hcore:=core_W_degrees A Q (by omega : 2≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn
  change (∀ i:I,2≤a i)∧(∀ x∈W,(nbr A x∩W).card+f x=h x+2)∧2*ex=T+(∑ i:I,(a i-2)) at hcore
  obtain ⟨ha,hdeg,hex⟩:=hcore
  have hTle:T≤2*ex:=by omega
  have hUW:U⊆W:=filter_subset _ _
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
  have hMin:=core_minimum_degree A Q (by omega : 2≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn
  have hdegOrig:∀ x∈W,GraphClassRows.d A x=h x+2:=by
    intro x hx
    have hh:=hMin x (mem_sdiff.mp hx).1
    have he:nbr A x∩coreSet A=nbr A x:=inter_eq_left.mpr (W_degree_original A x hs hx)
    rw [he,nbr_card] at hh
    dsimp [h]
    rw [he,nbr_card]
    omega
  have hcapH:∀ x∈W,h x+2≤k:=by
    intro x hx
    have hsub:nbr A x⊆univ.filter (Q x):=fun y hy=>mem_filter.mpr ⟨mem_univ _,hAQ x y (mem_filter.mp hy).2⟩
    have hh:=card_le_card hsub
    rw [nbr_card,hQdeg,hdegOrig x hx] at hh
    exact hh
  rcases large_U_small_hub_or_bound A Q W U h hUW hU rfl hr hs hl hQloop hQdeg hQW hQnear hdegUpper hUdeg hcapH with hb|⟨v,hvW,j,hj,hvj,hzero⟩
  · exact Or.inl (by omega)
  · by_cases hvU:v∈U
    · rcases small_U_hub_finish A Q W U h v hUW hU hr hj hvU rfl hTle hs hl hAQ hQsym hQloop hQdeg hQW hQnear hdegUpper hUdeg hvj hzero with hb|hb
      · exact Or.inl hb
      · exact Or.inr (Or.inl hb)
    · right; right
      have hf0:f v≠0:=fun he=>hvU (mem_filter.mpr ⟨hvW,he⟩)
      have hfpos:0<f v:=by omega
      obtain ⟨i,hi⟩:=card_pos.mp hfpos
      have hvA:A v i.val=true:=(mem_filter.mp (mem_filter.mp hi).2).2
      let L:=supportLeaves A i.val
      have hLQ:∀ x∈L,Q v x:=fun x hx=>(hQE v hvW i x (mem_insert_of_mem hx)).mpr hvA
      have hLnon:∀ x∈L,A v x=false:=by
        intro x hx
        by_contra! hA
        have hvx:A v x=true:=by cases he:A v x <;> simp_all
        have hvs:v=i.val:=(hleaf i x hx v).mp (by rw [hs]; exact hvx)
        exact (hsW i) (hvs ▸ hvW)
      have hsiL:i.val∉L:=by
        intro hx
        exact Finset.disjoint_left.mp (support_not_leaf A Q (by omega : 2≤k) hs hl hAQ hQdeg hQloop hcover) i.property (mem_filter.mp hx).1
      have hLa:L.card+a i=k:=by
        have hh:=hsize i
        change (insert i.val L).card+a i=k+1 at hh
        rw [card_insert_of_notMem hsiL] at hh
        omega
      have hsex:(a i-2)≤∑ l:I,(a l-2):=single_le_sum (f:=fun l:I=>a l-2) (fun _ _=>Nat.zero_le _) (mem_univ i)
      exact small_coloured_hub_excess A Q W U L h v i.val hUW hU hr ht hj rfl hvW hvU
        (fun hsU=>hsW i (hUW hsU)) hs hvA hAQ (hQdeg v) hLQ hLnon hLa (ha i) (hdegOrig v hvW) hvj hzero (by omega)
#print axioms original_large_U_bound
theorem original_nonexceptional_periodicity_bound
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
    (hcheap:t+((edgeSet A).card-n)+2≤p+HubEndpointCheck.sFor d p) : False := by
  have hS:=HubEndpointCheck.sFor_le_dminus2 hd hp hpd hpar hne42 hne43
  have hsmall:t+((edgeSet A).card-n)≤d+p-1-3:=by omega
  have hh:=cheap_nonexceptional_reduces_large_U A Q hd hp hpd hpar hne42 hne43 ht hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hminimal hcheap hsmall
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let D:=W.filter (fun x=>f x=2)
  let r:=U.card-(d+p)
  change D=∅∧Fintype.card I<t∧d+p+d≤U.card at hh
  obtain ⟨hD,_,hUr⟩:=hh
  have hr:d≤r:=by dsimp [r]; omega
  have hU:U.card=d+p-1+1+r:=by dsimp [r]; omega
  have hn':n=t*((d+p-1)+1)+d:=by
    have he:d+p-1+1=d+p:=by omega
    rw [he]; exact hn
  have hcase:=original_shape_cases A Q (by omega : 5≤d+p-1) ht (by omega : 1≤d) (by omega : d≤d+p-1) hn' hs hl hAQ hQsym hQdeg hQloop hcover hconn hsmall
  have hcap:∀ x∈W,f x≤2:=hcase.1
  have hmul:=Nat.mul_le_mul_right (d+p) ht
  have hbound:=original_large_U_bound A Q (by omega : 5≤d+p-1) ht (by omega : 1≤r) (by omega : d+p-1+1<n) hs hl hAQ hQsym hQdeg hQloop hcover hconn hU hcap hD
  rcases hbound with h|⟨h,_⟩|h <;> omega
#print axioms original_nonexceptional_periodicity_bound

theorem original_low_residue_periodicity_bound
    (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k t ρ:ℕ}
    (hk:5≤k) (ht:2≤t) (hρ:1≤ρ) (hρk:ρ≤k) (hn:n=t*(k+1)+ρ)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (hwsmall:t+((edgeSet A).card-n)≤k-3)
    (hcheap:t+((edgeSet A).card-n)<k-ρ)
    (hexc:ρ=1→t+((edgeSet A).card-n)<k-3) : False := by
  have hh:=cheap_low_residue_reduces_large_U A Q hk ht hρ hρk hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hwsmall hcheap
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let D:=W.filter (fun x=>f x=2)
  let r:=U.card-(k+1)
  change D=∅∧Fintype.card I<t∧k+1+ρ≤U.card at hh
  obtain ⟨hD,_,hUr⟩:=hh
  have hr:ρ≤r:=by dsimp [r]; omega
  have hU:U.card=k+1+r:=by dsimp [r]; omega
  have hcase:=original_shape_cases A Q hk ht hρ hρk hn hs hl hAQ hQsym hQdeg hQloop hcover hconn hwsmall
  have hcap:∀ x∈W,f x≤2:=hcase.1
  have hmul:=Nat.mul_le_mul_right (k+1) ht
  have hbound:=original_large_U_bound A Q hk ht (by omega : 1≤r) (by omega : k+1<n) hs hl hAQ hQsym hQdeg hQloop hcover hconn hU hcap hD
  rcases hbound with h|⟨h1,h2⟩|h
  · omega
  · have hρ1:ρ=1:=by omega
    have h3:=hexc hρ1
    omega
  · omega
#print axioms original_low_residue_periodicity_bound
end ShapeReduction
