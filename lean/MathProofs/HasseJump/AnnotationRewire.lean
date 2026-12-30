import MathProofs.HasseJump.AnnotationData

/-! # Changing a label and adding arcs on the old labels
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
open HasseTreedepth Param

variable {K L I J A B : Type}

structure Rule (K L : Type) where
  send : K → L
  add : Bool → K → K → Bool

namespace Rule

def up (r : Rule K L) : Rule (K × Bool) (L × Bool) :=
  ⟨marked r.send,fun b i j => r.add b i.1 j.1⟩

def extra (r : Rule K L) (b : Bool) (xs : List K) :=
  (xs ×ˢ xs).filter (fun z => r.add b z.1 z.2)

def base (r : Rule K L) (s : BaseData K) : BaseData L :=
  (s.1.map r.send,s.2.1.map (Raw.relabel r.send),
    (s.2.2.1 ++ r.extra false s.1).map (Raw.relabel r.send),
    (s.2.2.2 ++ r.extra true s.1).map (Raw.relabel r.send))

def liftMap (r : Rule K L) (lower : A → B)
    (s : BaseData K × List A) : BaseData L × List B :=
  (r.base s.1,s.2.map lower)

def applyStore (r : Rule K L) : StoreData K → StoreData L :=
  r.liftMap (r.up.liftMap (r.up.up.liftMap (r.up.up.up.liftMap r.up.up.up.up.base)))

end Rule

structure Matches (e : K → I) (d : L → J) (r : Rule K L) (t : Rule I J) : Prop where
  send : ∀ x, d (r.send x) = t.send (e x)
  add : ∀ b x y, r.add b x y = t.add b (e x) (e y)

variable {e : K → I} {d : L → J} {r : Rule K L} {t : Rule I J}

theorem Matches.up (h : Matches e d r t) :
    Matches (marked e) (marked d) r.up t.up :=
  ⟨fun x => Prod.ext (h.send x.1) rfl,fun b x y => h.add b x.1 y.1⟩

theorem mapped_image [DecidableEq I] [DecidableEq J] {a : A → B} {c : A → I} {g : B → J}
    {f : I → J} (h : ∀ x, g (a x) = f (c x)) (xs : List A) :
    ((xs.map a).map g).toFinset = (xs.map c).toFinset.image f := by
  ext y
  simp only [List.mem_toFinset,Finset.mem_image,List.mem_map]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨c x,⟨x,hx,rfl⟩,(h x).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨a x,⟨x,hx,rfl⟩,h x⟩

variable [DecidableEq I] [DecidableEq J]

theorem Matches.extra (h : Matches e d r t) (b : Bool) (xs : List K) :
    ((r.extra b xs).map (Raw.relabel e)).toFinset =
      ((xs.map e).toFinset ×ˢ (xs.map e).toFinset).filter (fun z => t.add b z.1 z.2 = true) := by
  ext ⟨i,j⟩
  simp only [Rule.extra,List.mem_toFinset,List.mem_map,List.mem_filter,
    Finset.mem_filter,Finset.mem_product]
  constructor
  · rintro ⟨⟨x,y⟩,⟨mem,a⟩,eq⟩
    obtain ⟨hx,hy⟩ := List.mem_product.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (e x,e y) = (i,j) from eq)
    exact ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,(h.add b x y).symm.trans a⟩
  · rintro ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩,a⟩
    exact ⟨(x,y),⟨List.mem_product.mpr ⟨hx,hy⟩,(h.add b x y).trans a⟩,rfl⟩

theorem Matches.pairMap (h : Matches e d r t) (z : K × K) :
    Raw.relabel d (Raw.relabel r.send z) = Raw.relabel t.send (Raw.relabel e z) :=
  Prod.ext (h.send z.1) (h.send z.2)

theorem Matches.arcs (h : Matches e d r t) (b : Bool) (xs : List K) (l : List (K × K)) :
    (((l ++ r.extra b xs).map (Raw.relabel r.send)).map (Raw.relabel d)).toFinset =
      Raw.insertArcs t.send (t.add b) (xs.map e).toFinset (l.map (Raw.relabel e)).toFinset := by
  have union (u v : List (I × I)) : (u ++ v).toFinset = u.toFinset ∪ v.toFinset := by
    ext z
    simp
  rw [mapped_image h.pairMap,List.map_append,union,Finset.image_union,
    h.extra,Raw.insertArcs]

theorem Matches.base (h : Matches e d r t) (s : BaseData K) :
    baseRead d (r.base s) = Raw.remap t.send t.add (baseRead e s) := by
  dsimp only [baseRead,Rule.base,Raw.remap]
  rw [h.arcs false,h.arcs true,mapped_image h.send,mapped_image h.pairMap]

def readPair {C : Type} [DecidableEq C] (e : K → I) (c : A → C)
    (s : BaseData K × List A) : Raw I × Finset C :=
  (baseRead e s.1,(s.2.map c).toFinset)

def movePair {C D : Type} [DecidableEq D] (t : Rule I J) (f : C → D)
    (s : Raw I × Finset C) : Raw J × Finset D :=
  (Raw.remap t.send t.add s.1,s.2.image f)

theorem Matches.liftMap {C D : Type} [DecidableEq C] [DecidableEq D]
    (h : Matches e d r t) {a : A → B} {c : A → C} {g : B → D} {f : C → D}
    (lower : ∀ x, g (a x) = f (c x)) (s : BaseData K × List A) :
    readPair d g (r.liftMap a s) = movePair t f (readPair e c s) :=
  Prod.ext (h.base _) (mapped_image lower s.2)

theorem Matches.store (h : Matches e d r t) (s : StoreData K) :
    storeRead d (r.applyStore s) = engine.remap t.send t.add (storeRead e s) := by
  letI := ground.lift.eq (((I × Bool) × Bool) × Bool)
  letI := ground.lift.eq (((J × Bool) × Bool) × Bool)
  letI := ground.lift.lift.eq ((I × Bool) × Bool)
  letI := ground.lift.lift.eq ((J × Bool) × Bool)
  letI := ground.lift.lift.lift.eq (I × Bool)
  letI := ground.lift.lift.lift.eq (J × Bool)
  let a := marked e
  let b := marked a
  let c := marked b
  let u := marked d
  let v := marked u
  let w := marked v
  have z := h.up.up.up.liftMap (a := r.up.up.up.up.base)
    (c := baseRead (marked c)) (g := baseRead (marked w))
    (f := Raw.remap t.up.up.up.up.send t.up.up.up.up.add) h.up.up.up.up.base
  have y := h.up.up.liftMap (a := r.up.up.up.liftMap r.up.up.up.up.base)
    (c := readOne c) (g := readOne w)
    (f := ground.lift.remap t.up.up.up.send t.up.up.up.add) z
  have x := h.up.liftMap
    (a := r.up.up.liftMap (r.up.up.up.liftMap r.up.up.up.up.base))
    (c := readTwo b) (g := readTwo v)
    (f := ground.lift.lift.remap t.up.up.send t.up.up.add) y
  exact h.liftMap
    (a := r.up.liftMap (r.up.up.liftMap (r.up.up.up.liftMap r.up.up.up.up.base)))
    (c := readThree a) (g := readThree u)
    (f := ground.lift.lift.lift.remap t.up.send t.up.add) x s

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire
