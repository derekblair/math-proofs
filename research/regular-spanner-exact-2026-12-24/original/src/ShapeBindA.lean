import ShapeCases
open Finset Classical GraphClassRows WindowStructure HubEndpointCheck ShapeANoHub
namespace ShapeReduction
variable {n:ℕ}
theorem core_shapeA_bound (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop)
    {d p t:ℕ} (hd:4≤d) (hp:2≤p) (hpd:p≤d) (hpar:(d*p)%2=0)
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
    (hwk:t+((edgeSet A).card-n)<d+p-1)
    : let W:=coreW A
      let I:Type:={x:Fin n // x∈supportSet A}
      let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
      let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
      let U:=W.filter (fun x=>f x=0)
      let D:=W.filter (fun x=>f x=2)
      let w:=t+((edgeSet A).card-n)
      (∀ x∈W,f x≤2)→D=∅→Fintype.card I=t→U.card=d→(insideEdges A W).card=w+d→False := by
  let W:=coreW A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let U:=W.filter (fun x=>f x=0)
  let D:=W.filter (fun x=>f x=2)
  let w:=t+((edgeSet A).card-n)
  let a:=∑ i:I,(Z i).card
  let h:=fun x=>(nbr A x∩coreSet A).card-2
  let T:=∑ x∈W,h x
  change (∀ x∈W,f x≤2)→D=∅→Fintype.card I=t→U.card=d→(insideEdges A W).card=w+d→False
  intro hcap hD hI hU hwE
  have hIpos:0<Fintype.card I:=by omega
  obtain ⟨i0⟩:=Fintype.card_pos_iff.mp hIpos
  have hnlarge:d+p-1+1<n:=by have hh:=Nat.mul_le_mul_right (d+p) ht; omega
  obtain ⟨hinj,hsW,hWT,hT,hsind,hleaf,hpart⟩:=core_support_partition A Q (by omega : 2≤d+p-1) hs hl hAQ hQsym hQdeg hQloop hcover
  have hcore:=core_W_degrees A Q (by omega : 2≤d+p-1) hnlarge hs hl hAQ hQsym hQdeg hQloop hcover hconn
  change (∀ i:I,2≤(Z i).card)∧(∀ x∈W,(nbr A x∩W).card+f x=h x+2)∧2*((edgeSet A).card-n)=T+∑ i:I,((Z i).card-2) at hcore
  obtain ⟨ha,hdeg,hex⟩:=hcore
  have hA:∀ x∈W,f x≤1:=by
    intro x hx
    have hh:=hcap x hx
    by_contra! h
    have h2:f x=2:=by omega
    have hxD:x∈D:=mem_filter.mpr ⟨hx,h2⟩
    rw [hD] at hxD; simp at hxD
  have hexcol:∀ x:Fin n,∃ c:Option I,x∈W→(c=none↔x∈U)∧∀ i:I,A x i.val=true↔c=some i:=by
    intro x
    by_cases hx:x∈W
    · by_cases h0:f x=0
      · refine ⟨none,fun _=>⟨by simp [U,hx,h0],?_⟩⟩
        intro i
        have he:(univ.filter (fun i:I=>x∈Z i))=∅:=card_eq_zero.mp h0
        constructor
        · intro hA
          have hi:i∈univ.filter (fun i:I=>x∈Z i):=mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hx,hA⟩⟩
          rw [he] at hi; simp at hi
        · simp
      · have h1:f x=1:=by have hh:=hA x hx; omega
        obtain ⟨i,hi⟩:=card_eq_one.mp h1
        refine ⟨some i,fun _=>⟨by simp [U,hx,h0],?_⟩⟩
        intro j
        have hh:j∈univ.filter (fun i:I=>x∈Z i)↔j∈({i}:Finset I):=by rw [hi]
        constructor
        · intro hA
          have hmem:j∈univ.filter (fun i:I=>x∈Z i):=mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hx,hA⟩⟩
          exact congrArg some (mem_singleton.mp (hh.mp hmem)).symm
        · intro he
          have hj:j=i:=(Option.some.inj he).symm
          exact (mem_filter.mp (mem_filter.mp (hh.mpr (mem_singleton.mpr hj))).2).2
    · exact ⟨none,fun h=>(hx h).elim⟩
  choose col hcol using hexcol
  have hcol0:∀ x∈W,col x=none↔x∈U:=fun x hx=>(hcol x hx).1
  have hbase:∀ x∈W,∀ i:I,A x i.val=true↔col x=some i:=fun x hx=>(hcol x hx).2
  have hdeg':∀ x∈W,(nbr A x∩W).card=h x+(if x∈U then 2 else 1):=by
    intro x hx
    have hh:=hdeg x hx
    by_cases hu:x∈U
    · have h0:f x=0:=(mem_filter.mp hu).2
      simp [hu]; omega
    · have h1:f x=1:=by have hh:=hA x hx; have h0:f x≠0:=fun he=>hu (mem_filter.mpr ⟨hx,he⟩); omega
      simp [hu]; omega
  let E:=fun i:I=>insert i.val (supportLeaves A i.val)
  have hExt:=regular_support_partition W (fun i:I=>i.val) (fun i:I=>supportLeaves A i.val) A Q hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart
  change (∀ i:I,E i⊆univ\W) ∧ (∀ i j:I,i≠j→Disjoint (E i) (E j)) ∧
    (∀ i:I,(E i).card+(Z i).card=(d+p-1)+1) ∧ (∀ v∈W,∀ i:I,∀ x∈E i,Q v x↔A v i.val=true) at hExt
  obtain ⟨hE,hEd,hsize,hQE⟩:=hExt
  have hInc:=actual_support_incidence W Z E (fun i=>(Z i).card) (fun _=>filter_subset _ _) (fun _=>rfl) hE hEd hpart hsize hcap
  change W.card=a+U.card-D.card∧_ at hInc
  have hW:W.card=a+d:=by have hh:=hInc.1; rw [hD,card_empty,hU,Nat.sub_zero] at hh; exact hh
  have haSum:a=(∑ i:I,((Z i).card-2))+2*t:=by
    dsimp [a]
    have he:∀ i:I,(Z i).card=(Z i).card-2+2:=by intro i; have hh:=ha i; omega
    rw [sum_congr rfl (fun i _=>he i),sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,hI]
    change (∑ i:I,((Z i).card-2))+t*2=_
    rw [mul_comm t 2]
  have hw:2*w=a+T:=by dsimp [w]; omega
  exact shapeA_original_cheap_impossible A Q W U i0.val col (fun i:I=>i.val) (fun i:I=>supportLeaves A i.val) h hd hp hpd hpar hne42 hne43 (hsW i0) (filter_subset _ _) hU hW rfl hw hwE hcheap hwk hs hl hAQ hQdeg hQloop hQsym hcover hinj hsW hWT hT hsind hleaf hpart hbase hcol0 hdeg' hminimal
#print axioms core_shapeA_bound
end ShapeReduction
