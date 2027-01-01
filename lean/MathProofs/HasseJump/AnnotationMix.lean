import MathProofs.HasseJump.AnnotationData

/-! # A list operation for combining two marked stores

Every pair of child markings is tried, including repetitions. Only
decoding passes to finite sets, so no equality test on the codes is
needed by this operation.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param Finset

variable {K I : Type} {G F : Type → Type} {M : CostModel}

private def combineBase (s t : BaseData K) : BaseData K :=
  (s.1 ++ t.1,
   (s.2.1 ++ t.2.1) ++ ((s.1 ×ˢ t.1) ++ (t.1 ×ˢ s.1)),
   s.2.2.1 ++ t.2.2.1,s.2.2.2 ++ t.2.2.2)

private def combineMore (f : G (K × Bool) → G (K × Bool) → G (K × Bool))
    (s t : More G K) : More G K :=
  (combineBase s.1 t.1,(s.2 ×ˢ t.2).map fun z => f z.1 z.2)

private def combine1 : (More BaseData K → More BaseData K → More BaseData K) :=
  combineMore (G := BaseData) combineBase

private def combine2 : (More (More BaseData) K → More (More BaseData) K → More (More BaseData) K) :=
  combineMore (G := More BaseData) combine1

private def combine3 : (More (More (More BaseData)) K → More (More (More BaseData)) K → More (More (More BaseData)) K) :=
  combineMore (G := More (More BaseData)) combine2

def mergeData (s t : StoreData K) : StoreData K :=
  combineMore (G := More (More (More BaseData))) combine3 s t

private theorem combineBase_eq [DecidableEq I] (e : K → I) (s t : BaseData K) :
    baseRead e (combineBase s t) = ground.mix (baseRead e s) (baseRead e t) := by
  have append {A B : Type} [DecidableEq B] (f : A → B) (xs ys : List A) :
      ((xs ++ ys).map f).toFinset = (xs.map f).toFinset ∪ (ys.map f).toFinset := by
    ext b
    simp only [List.map_append,List.mem_toFinset,List.mem_append,mem_union]
  have cross (xs ys : List K) :
      ((xs ×ˢ ys).map (Raw.relabel e)).toFinset =
        (xs.map e).toFinset ×ˢ (ys.map e).toFinset := by
    ext z
    simp only [List.mem_toFinset,List.mem_map,mem_product]
    constructor
    · rintro ⟨⟨a,b⟩,m,rfl⟩
      exact ⟨⟨a,(List.mem_product.mp m).1,rfl⟩,⟨b,(List.mem_product.mp m).2,rfl⟩⟩
    · rintro ⟨⟨a,ma,ha⟩,⟨b,mb,hb⟩⟩
      exact ⟨(a,b),List.mem_product.mpr ⟨ma,mb⟩,Prod.ext ha hb⟩
  simp only [baseRead,combineBase,ground,Raw.mix,append,cross]

private theorem combineMore_eq [DecidableEq I] (e : K → I) (o : Ops F)
    (d : G (K × Bool) → F (I × Bool))
    (f : G (K × Bool) → G (K × Bool) → G (K × Bool))
    (ih : ∀ s t, d (f s t) = o.mix (d s) (d t)) (s t : More G K) :
    letI := o.eq (I × Bool)
    moreRead (G := G) (F := F) e d (combineMore (G := G) f s t) =
      o.lift.mix (moreRead (G := G) (F := F) e d s) (moreRead (G := G) (F := F) e d t) := by
  letI := o.eq (I × Bool)
  refine Prod.ext (combineBase_eq e s.1 t.1) ?_
  change (((s.2 ×ˢ t.2).map fun z => f z.1 z.2).map d).toFinset =
    ((s.2.map d).toFinset ×ˢ (t.2.map d).toFinset).image fun z => o.mix z.1 z.2
  ext z
  simp only [List.mem_toFinset,List.mem_map,mem_image,mem_product]
  constructor
  · rintro ⟨_,⟨⟨a,b⟩,m,rfl⟩,rfl⟩
    exact ⟨(d a,d b),⟨⟨a,(List.mem_product.mp m).1,rfl⟩,
      ⟨b,(List.mem_product.mp m).2,rfl⟩⟩,(ih a b).symm⟩
  · rintro ⟨v,⟨⟨a,ma,ha⟩,⟨b,mb,hb⟩⟩,rfl⟩
    refine ⟨f a b,⟨(a,b),List.mem_product.mpr ⟨ma,mb⟩,rfl⟩,?_⟩
    rw [ih,ha,hb]

theorem mergeData_eq [DecidableEq I] (e : K → I) (s t : StoreData K) :
    storeRead e (mergeData s t) = engine.mix (storeRead e s) (storeRead e t) := by
  let a := marked e
  let b := marked a
  let c := marked b
  let d := marked c
  have one := combineMore_eq c ground (baseRead d) combineBase (combineBase_eq d)
    (G := BaseData)
  have two := combineMore_eq b ground.lift (readOne c) combine1 one
    (G := More BaseData)
  have three := combineMore_eq a ground.lift.lift (readTwo b)
    combine2 two (G := More (More BaseData))
  exact combineMore_eq (G := More (More (More BaseData))) e ground.lift.lift.lift (readThree a)
    combine3 three s t

private theorem pts_combineBase [Code K] :
    PTS M fun q : BaseData K × BaseData K => combineBase q.1 q.2 := by
  have s : PTS M fun q : BaseData K × BaseData K => q.1 := PTS.fst
  have t : PTS M fun q : BaseData K × BaseData K => q.2 := PTS.snd
  have both := PTS.append' (PTS.product' s.fst' t.fst') (PTS.product' t.fst' s.fst')
  exact (PTS.append' s.fst' t.fst').pair
    ((PTS.append' (PTS.append' s.snd'.fst' t.snd'.fst') both).pair
      ((PTS.append' s.snd'.snd'.fst' t.snd'.snd'.fst').pair
        (PTS.append' s.snd'.snd'.snd' t.snd'.snd'.snd')))

private theorem pts_combineMore [Code K] [Code (G (K × Bool))]
    {f : G (K × Bool) → G (K × Bool) → G (K × Bool)}
    (h : PTS M fun q : G (K × Bool) × G (K × Bool) => f q.1 q.2) :
    PTS M fun q : More G K × More G K => combineMore f q.1 q.2 :=
  ((PTS.fst.fst'.pair PTS.snd.fst').comp pts_combineBase).pair
    ((PTS.product' PTS.fst.snd' PTS.snd.snd').comp (PTS.map' h))

set_option synthInstance.maxSize 1024 in
theorem pts_mergeData [Code K] :
    PTS M fun z : StoreData K × StoreData K => mergeData z.1 z.2 :=
  pts_combineMore (K := K) (G := More (More (More BaseData))) (f := combine3)
    (pts_combineMore (K := (K × Bool)) (G := More (More BaseData)) (f := combine2)
      (pts_combineMore (K := ((K × Bool) × Bool)) (G := More BaseData) (f := combine1)
        (pts_combineMore (K := (((K × Bool) × Bool) × Bool)) (G := BaseData) (f := combineBase) pts_combineBase)))

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
