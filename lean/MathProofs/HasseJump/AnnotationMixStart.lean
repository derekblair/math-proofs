import MathProofs.HasseJump.AnnotationMix

/-! # Initial marked stores

The two possible bits are kept at every level, even for an empty
input. Decoding then identifies the two copies of the empty marking.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param Finset

variable {K I : Type} {G F : Type → Type} {M : CostModel}

private def initialBase : Option K → BaseData K
  | none => ([],[],[],[])
  | some i => ([i],[],[],[])

private def initialMore (f : Option (K × Bool) → G (K × Bool)) (a : Option K) : More G K :=
  (initialBase a,[f (a.map fun i => (i,false)),f (a.map fun i => (i,true))])

private def initial1 : (Option K → More BaseData K) :=
  initialMore (G := BaseData) initialBase

private def initial2 : (Option K → More (More BaseData) K) :=
  initialMore (G := More BaseData) initial1

private def initial3 : (Option K → More (More (More BaseData)) K) :=
  initialMore (G := More (More BaseData)) initial2

def startData (a : Option K) : StoreData K :=
  initialMore (G := More (More (More BaseData))) initial3 a

private theorem initialBase_eq [DecidableEq I] (e : K → I) (a : Option K) :
    baseRead e (initialBase a) = ground.start (a.map e) := by
  cases a <;> simp [baseRead,initialBase,ground,Raw.start]

private theorem initialMore_eq [DecidableEq I] (e : K → I) (o : Ops F)
    (d : G (K × Bool) → F (I × Bool)) (f : Option (K × Bool) → G (K × Bool))
    (ih : ∀ a, d (f a) = o.start (a.map (marked e))) (a : Option K) :
    letI := o.eq (I × Bool)
    moreRead (G := G) (F := F) e d (initialMore (G := G) f a) = o.lift.start (a.map e) := by
  letI := o.eq (I × Bool)
  refine Prod.ext (initialBase_eq e a) ?_
  let add := fun b : Bool => o.start ((a.map e).map fun i => (i,b))
  have one (b : Bool) : d (f (a.map fun i => (i,b))) = add b := by
    rw [ih]
    cases a <;> rfl
  change ([f (a.map fun i => (i,false)),f (a.map fun i => (i,true))].map d).toFinset =
    univ.image add
  ext z
  simp only [List.mem_toFinset,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
    or_false,one,mem_image,mem_univ,true_and]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  · rintro ⟨b,rfl⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl

theorem startData_eq [DecidableEq I] (e : K → I) (a : Option K) :
    storeRead e (startData a) = engine.start (a.map e) := by
  let i := marked e
  let j := marked i
  let k := marked j
  let l := marked k
  have one := initialMore_eq k ground (baseRead l) initialBase (initialBase_eq l)
    (G := BaseData)
  have two := initialMore_eq j ground.lift (readOne k) initial1 one
    (G := More BaseData)
  have three := initialMore_eq i ground.lift.lift (readTwo j)
    initial2 two (G := More (More BaseData))
  exact initialMore_eq (G := More (More (More BaseData))) e ground.lift.lift.lift (readThree i)
    initial3 three a

private theorem pts_initialBase [Code K] : PTS M fun x : K => initialBase (some x) :=
  (PTS.cons' PTS.ident (PTS.const [])).pair (PTS.const ([],[],[]))

private theorem pts_initialMore [Code K] [Code (G (K × Bool))]
    {f : Option (K × Bool) → G (K × Bool)}
    (h : PTS M fun x : K × Bool => f (some x)) :
    PTS M fun x : K => initialMore f (some x) :=
  pts_initialBase.pair (PTS.cons' ((PTS.ident.pair (PTS.const false)).comp h)
    (PTS.cons' ((PTS.ident.pair (PTS.const true)).comp h) (PTS.const [])))

set_option synthInstance.maxSize 1024 in
theorem pts_startData [Code K] : PTS M fun x : K => startData (some x) :=
  pts_initialMore (K := K) (G := More (More (More BaseData))) (f := initial3)
    (pts_initialMore (K := (K × Bool)) (G := More (More BaseData)) (f := initial2)
      (pts_initialMore (K := ((K × Bool) × Bool)) (G := More BaseData) (f := initial1)
        (pts_initialMore (K := (((K × Bool) × Bool) × Bool)) (G := BaseData) (f := initialBase) pts_initialBase)))

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
