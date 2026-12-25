import CoreSupport
open Finset Classical GraphClassRows WindowStructure
namespace ShapeReduction
variable {n:ℕ}
noncomputable def supportLeaves (A:Fin n→Fin n→Bool) (s:Fin n):Finset (Fin n):= (leafSet A).filter (fun l=>A l s=true)
theorem core_support_partition (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:2≤k) (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y) :
    let W:=coreW A
    let I:Type:={x : Fin n // x∈supportSet A}
    let sup:I→Fin n:=Subtype.val
    let T: I→Finset (Fin n):=fun i=>supportLeaves A (sup i)
    Function.Injective sup ∧ (∀ i,sup i∉W) ∧ (∀ i,Disjoint W (T i)) ∧
    (∀ i,(T i).Nonempty) ∧ (∀ i j,A (sup i) (sup j)=false) ∧
    (∀ i,∀ l∈T i,∀ x,A l x=true↔x=sup i) ∧
    ∀ x∉W,∃ i,x∈insert (sup i) (T i) := by
  let W:=coreW A
  let I:Type:={x : Fin n // x∈supportSet A}
  let sup:I→Fin n:=Subtype.val
  let T:I→Finset (Fin n):=fun i=>supportLeaves A (sup i)
  have hsup:∀ i: I,sup i∈supportSet A:=fun i=>i.property
  have hsW:∀ i: I,sup i∉W:=by intro i hi; exact (mem_sdiff.mp hi).2 (hsup i)
  have hWT:∀ i: I,Disjoint W (T i):=by
    intro i
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_filter.mp hy).1
  have hT:∀ i:I,(T i).Nonempty:=by
    intro i
    obtain ⟨l,hlf,hls⟩:=(mem_filter.mp (hsup i)).2
    exact ⟨l,mem_filter.mpr ⟨hlf,hls⟩⟩
  have hleaf:∀ i:I,∀ l∈T i,∀ x,A l x=true↔x=sup i:=by
    intro i l hlt x
    obtain ⟨s,hsl⟩:=leaf_unique A (mem_filter.mp hlt).1
    have hs':sup i=s:=(hsl _).mp (mem_filter.mp hlt).2
    rw [hsl x,hs']
  have hpart:∀ x∉W,∃ i:I,x∈insert (sup i) (T i):=by
    intro x hx
    by_cases h:x∈supportSet A
    · exact ⟨⟨x,h⟩,mem_insert_self _ _⟩
    · have hxL:x∈leafSet A:=by
        by_contra hh
        exact hx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hh⟩,h⟩)
      obtain ⟨s,hs'⟩:=leaf_unique A hxL
      have hxs:A x s=true:=(hs' s).mpr rfl
      have hsS:s∈supportSet A:=mem_filter.mpr ⟨mem_univ _,x,hxL,hxs⟩
      exact ⟨⟨s,hsS⟩,mem_insert_of_mem (mem_filter.mpr ⟨hxL,hxs⟩)⟩
  exact ⟨Subtype.val_injective,hsW,hWT,hT,fun i j=>supports_independent A Q hk hs hl hAQ hQsym hQdeg hQloop hcover _ (hsup i) _ (hsup j),hleaf,hpart⟩
#print axioms core_support_partition
theorem core_W_degrees (A:Fin n→Fin n→Bool) (Q:Fin n→Fin n→Prop) {k:ℕ}
    (hk:2≤k) (hn:k+1<n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (hAQ:∀ x y,A x y=true→Q x y) (hQsym:∀ x y,Q x y↔Q y x)
    (hQdeg:∀ x,(univ.filter (Q x)).card=k)
    (hQloop:∀ x,¬Q x x) (hcover:∀ x y,Q x y→stripNear A univ x y)
    (hconn:∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b) :
    let W:=coreW A
    let I:Type:={x:Fin n // x∈supportSet A}
    let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
    let a:=fun i:I=>(Z i).card
    let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
    let h:=fun x=>(nbr A x∩coreSet A).card-2
    (∀ i:I,2≤a i) ∧
    (∀ x∈W,(nbr A x∩W).card+f x=h x+2) ∧
    2*((edgeSet A).card-n)=(∑ x∈W,h x)+(∑ i:I,(a i-2)) := by
  let W:=coreW A
  let S:=supportSet A
  let C:=coreSet A
  let I:Type:={x:Fin n // x∈supportSet A}
  let Z:=fun i:I=>W.filter (fun v=>A v i.val=true)
  let a:=fun i:I=>(Z i).card
  let f:=fun x:Fin n=>(univ.filter (fun i:I=>x∈Z i)).card
  let h:=fun x=>(nbr A x∩C).card-2
  have hSC:S⊆C:=by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun hxL=>Finset.disjoint_left.mp (support_not_leaf A Q hk hs hl hAQ hQdeg hQloop hcover) hx hxL⟩
  have hpart:W∪S=C:=sdiff_union_of_subset hSC
  have hWS:Disjoint W S:=by
    apply Finset.disjoint_left.mpr; intro x hx hx'; exact (mem_sdiff.mp hx).2 hx'
  have hMin:=core_minimum_degree A Q hk hn hs hl hAQ hQsym hQdeg hQloop hcover hconn
  have hZ:∀ i:I,Z i=nbr A i.val∩C:=by
    intro i
    ext x
    simp only [Z,nbr,mem_filter,mem_inter,mem_univ,true_and]
    constructor
    · intro ⟨hx,hA⟩
      exact ⟨by rw [hs]; exact hA,(mem_sdiff.mp hx).1⟩
    · intro ⟨hA,hx⟩
      have hA':A x i.val=true:=by rwa [hs]
      refine ⟨mem_sdiff.mpr ⟨hx,?_⟩,hA'⟩
      intro hxS
      rw [supports_independent A Q hk hs hl hAQ hQsym hQdeg hQloop hcover _ i.property _ hxS] at hA
      contradiction
  have ha:∀ i:I,2≤a i:=by
    intro i
    dsimp [a]; rw [hZ]
    exact hMin i.val (hSC i.property)
  have hcard:∀ x∈W,f x=(nbr A x∩S).card:=by
    intro x hx
    let B:=univ.filter (fun i:I=>x∈Z i)
    have he:B.image Subtype.val=nbr A x∩S:=by
      ext y
      constructor
      · intro hy
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).2).2⟩,i.property⟩
      · intro hy
        refine mem_image.mpr ⟨⟨y,(mem_inter.mp hy).2⟩,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨hx,(mem_filter.mp (mem_inter.mp hy).1).2⟩⟩,rfl⟩
    change B.card=(nbr A x∩S).card
    rw [←he,card_image_of_injective _ Subtype.val_injective]
  have hdeg:∀ x∈W,(nbr A x∩W).card+f x=h x+2:=by
    intro x hx
    have he:nbr A x∩C=(nbr A x∩W)∪(nbr A x∩S):=by
      ext y
      simp only [mem_inter,mem_union]
      have hh:y∈C↔y∈W∨y∈S:=by rw [←hpart,mem_union]
      tauto
    have hd:Disjoint (nbr A x∩W) (nbr A x∩S):=by
      apply Finset.disjoint_left.mpr
      intro y hy hz
      exact Finset.disjoint_left.mp hWS (mem_inter.mp hy).2 (mem_inter.mp hz).2
    have hcount:=congrArg Finset.card he
    rw [card_union_of_disjoint hd,←hcard x hx] at hcount
    have hmin:=hMin x (mem_sdiff.mp hx).1
    change 2≤(nbr A x∩C).card at hmin
    dsimp [h]
    omega
  have hex:=(core_degree_excess A Q hk hn hs hl hAQ hQsym hQdeg hQloop hcover hconn).2
  change 2*((edgeSet A).card-n)=∑ x∈C,h x at hex
  rw [←hpart,sum_union hWS] at hex
  have hsum:(∑ x∈S,h x)=∑ i:I,(a i-2):=by
    have he: (univ:Finset I).image Subtype.val=S:=by
      ext x; simp [I,S]
    rw [←he,sum_image (fun _ _ _ _ hh=>Subtype.val_injective hh)]
    apply sum_congr rfl
    intro i hi
    dsimp [h,a]
    rw [hZ i]
  rw [hsum] at hex
  change (∀ i:I,2≤a i)∧(∀ x∈W,(nbr A x∩W).card+f x=h x+2)∧2*((edgeSet A).card-n)=(∑ x∈W,h x)+(∑ i:I,(a i-2))
  exact ⟨ha,hdeg,hex⟩
#print axioms core_W_degrees
end ShapeReduction
