import LargeUWhole
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
theorem low_excess_core_partition (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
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
    (∀ x∈W,f x≤1)∧n=Fintype.card I*(k+1)+U.card∧
    (U=∅→(k+1)∣n) := by
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let E:=fun i:I=>insert i.val (supportLeaves A i.val)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let D:=W.filter (fun x=>f x=2)
  let a:=fun i:I=>(Z i).card
  let h:=fun x=>(nbr A x∩coreSet A).card-2
  let T:=∑ x∈W,h x
  let ex:=(edgeSet A).card-n
  obtain ⟨hinj,hsW,hWT,hT,hsind,hleaf,hpart⟩:=core_support_partition A Q (by omega : 2≤k) hs hl hAQ hQsym hQdeg hQloop hcover
  have hExt:=regular_support_partition W (fun i:I=>i.val) (fun i:I=>supportLeaves A i.val) A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i:I,E i⊆univ\W) ∧ (∀ i j:I,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i:I,(E i).card+a i=k+1) ∧ (∀ v∈W,∀ i:I,∀ x∈E i,Q v x↔A v i.val=true) at hExt
  obtain ⟨hE,hEd,hsize,hQE⟩:=hExt
  have hQext:∀ v∈W,∀ i:I,∀ y∈E i,Q v y↔v∈Z i:=by intro v hv i y hy; rw [hQE v hv i y hy]; simp [Z,hv]
  have hcore:=core_W_degrees A Q (by omega : 2≤k) hn hs hl hAQ hQsym hQdeg hQloop hcover hconn
  change (∀ i:I,2≤a i)∧(∀ x∈W,(nbr A x∩W).card+f x=h x+2)∧2*ex=T+(∑ i:I,(a i-2)) at hcore
  obtain ⟨ha,_,hex⟩:=hcore
  have hbound:∀ x∈W,f x*(k-1)≤k+2*ex-T:=support_neighbour_budget W E Z Q a hEd hsize ha hQext hQdeg hex
  have hcap:∀ x∈W,f x≤1:=by
    intro x hx
    by_contra! h
    have hh:=double_excess_from_budget hk (by omega : T≤2*ex) h (hbound x hx)
    change 2*ex≤k-3 at hsmall
    omega
  have hInc:=actual_support_incidence W Z E a (fun _=>filter_subset _ _) (fun _=>rfl) hE hEd hpart hsize (fun x hx=>le_trans (hcap x hx) (by omega : 1≤2))
  have hD:D.card=0:=by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh:=hcap x (mem_filter.mp hx).1
    have h2:f x=2:=(mem_filter.mp hx).2
    omega
  have hcount:=hInc.2.2.1
  change n+D.card=Fintype.card I*(k+1)+U.card at hcount
  rw [hD,add_zero] at hcount
  refine ⟨hcap,hcount,?_⟩
  intro hU
  change U=∅ at hU
  rw [hU,card_empty,add_zero,mul_comm] at hcount
  exact ⟨Fintype.card I,hcount⟩
#print axioms low_excess_core_partition
theorem rigidity_local_slack (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    (W U:Finset (Fin n)) (h:Fin n→ℕ) (x:Fin n) {k ex:ℕ}
    (hx:x∈W) (hxU:x∈U) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y)
    (hQloop:¬Q x x) (hQdeg:(univ.filter (Q x)).card=k)
    (hQW:∀ y,Q x y→y∈W) (hQnear:∀ y,Q x y→stripNear A W x y)
    (hdeg:∀ y∈W,(nbr A y∩W).card=h y+1+indicator (y∈U))
    (hex:(∑ y∈W,h y)≤2*ex) (hsmall:2*ex≤k-3) (hk:5≤k) :
    let N:=nbr A x∩W
    let R:=W\insert x N
    let P:=N∩U
    let F:=fun y:Fin n=>nbr A y∩R
    let V:=(R.filter (Q x))
    let μ:=(∑ y∈N,(F y).card)-V.card
    (V⊆N.biUnion F) ∧
    (∑ y∈R,h y)+(∑ y∈N,(nbr A y∩N).card)+μ+1≤P.card := by
  let N:=nbr A x∩W
  let R:=W\insert x N
  let P:=N∩U
  let F:=fun y:Fin n=>nbr A y∩R
  let V:=R.filter (Q x)
  let μ:=(∑ y∈N,(F y).card)-V.card
  have hxN:x∉N:=by simp [N,nbr,hl]
  have hNW:N⊆W:=inter_subset_right
  have hsub:V⊆N.biUnion F:=by
    intro z hz
    obtain ⟨hzR,hq⟩:=mem_filter.mp hz
    have hzW: z∈W:=(mem_sdiff.mp hzR).1
    have hzne:z≠x:=fun he=>(mem_sdiff.mp hzR).2 (he.symm ▸ mem_insert_self x N)
    have hzN:z∉N:=fun he=>(mem_sdiff.mp hzR).2 (mem_insert_of_mem he)
    rcases hQnear z hq with he|he|⟨y,hyW,hxy,hyz⟩
    · exact (hzne he.symm).elim
    · exact (hzN (by simp [N,nbr,he,hzW])).elim
    · exact mem_biUnion.mpr ⟨y,by simp [N,nbr,hxy,hyW],mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hyz⟩,hzR⟩⟩
  have hVle:V.card≤∑ y∈N,(F y).card:=(card_le_card hsub).trans card_biUnion_le
  have hμadd:μ+V.card=∑ y∈N,(F y).card:=by dsimp [μ]; omega
  have hQeq:N∪V=univ.filter (Q x):=by
    ext y
    simp only [mem_union,mem_filter,mem_univ,true_and,V]
    constructor
    · rintro (hy|⟨hy,hq⟩)
      · exact hAQ x y (mem_filter.mp (mem_inter.mp hy).1).2
      · exact hq
    · intro hq
      by_cases hyN:y∈N
      · exact Or.inl hyN
      · have hyne:y≠x:=fun he=>hQloop (he ▸ hq)
        exact Or.inr ⟨mem_sdiff.mpr ⟨hQW y hq,by simp [hyne,hyN]⟩,hq⟩
  have hdis:Disjoint N V:=by apply Finset.disjoint_left.mpr; intro y hy hy'; exact (mem_sdiff.mp (mem_filter.mp hy').1).2 (mem_insert_of_mem hy)
  have hQcard:=congrArg Finset.card hQeq
  rw [card_union_of_disjoint hdis,hQdeg] at hQcard
  have hlocal:∀ y∈N,(F y).card+(nbr A y∩N).card=h y+indicator (y∈U):=by
    intro y hy
    have hyW: y∈W:=hNW hy
    have hxNy:x∈nbr A y∩W:=by simp [nbr,hs y x,(mem_filter.mp (mem_inter.mp hy).1).2,hx]
    have he: (F y)∪insert x (nbr A y∩N)=nbr A y∩W:=by
      ext z
      simp only [F,mem_union,mem_inter,mem_insert,R,mem_sdiff]
      constructor
      · rintro (⟨hz,hzW,_⟩|rfl|⟨hz,hzN⟩)
        · exact ⟨hz,hzW⟩
        · exact mem_inter.mp hxNy
        · exact ⟨hz,hNW hzN⟩
      · intro ⟨hz,hzW⟩
        by_cases hzx:z=x
        · exact Or.inr (Or.inl hzx)
        · by_cases hzN:z∈N
          · exact Or.inr (Or.inr ⟨hz,hzN⟩)
          · exact Or.inl ⟨hz,hzW,by simp [hzx,hzN]⟩
    have hd:Disjoint (F y) (insert x (nbr A y∩N)):=by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      apply (mem_sdiff.mp (mem_inter.mp hz).2).2
      rcases mem_insert.mp hz' with rfl|hz'
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mp hz').2
    have hc:=congrArg Finset.card he
    rw [card_union_of_disjoint hd,card_insert_of_notMem (fun hh=>hxN (mem_inter.mp hh).2),hdeg y hyW] at hc
    omega
  have hsum:=sum_congr (s₁:=N) rfl hlocal
  rw [sum_add_distrib,sum_add_distrib] at hsum
  have hP:(∑ y∈N,indicator (y∈U))=P.card:=by
    have he:N.filter (fun y=>y∈U)=P:=by ext y; simp [P]
    rw [←he,card_filter]
    rfl
  rw [hP] at hsum
  have hnx:N.card=h x+2:=by dsimp [N]; rw [hdeg x hx]; simp [indicator,hxU]
  have hpart:insert x N∪R=W:=by
    exact union_sdiff_of_subset (by intro y hy; rcases mem_insert.mp hy with he|hy; exact he ▸ hx; exact hNW hy)
  have hRdis:Disjoint (insert x N) R:=by
    apply Finset.disjoint_left.mpr; intro y hy hy'; exact (mem_sdiff.mp hy').2 hy
  have hsumW:=congrArg (fun X:Finset (Fin n)=>∑ y∈X,h y) hpart
  rw [sum_union hRdis,sum_insert hxN] at hsumW
  change V⊆N.biUnion F ∧ (∑ y∈R,h y)+(∑ y∈N,(nbr A y∩N).card)+μ+1≤P.card
  exact ⟨hsub,by omega⟩
#print axioms rigidity_local_slack
end ShapeReduction
