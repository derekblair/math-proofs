import MathProofs.HasseJump.AnnotationData

/-! # Reading point and cut witnesses from lists

Every test uses only projections, Boolean operations and scans. Equal
decoded entries may occur repeatedly. The scans retain their truth values.
-/

namespace HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests

variable {K I : Type} {G F : Type → Type}

def implies (a b : Bool) := !a || b

theorem implies_iff (a b : Bool) : implies a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [implies]

def hits (xs : List (K × K)) (p q : K → Bool) :=
  xs.any fun x => p x.1 && q x.2

def meets (s : BaseData K) (p q : K → Bool) :=
  s.1.any fun x => p x && q x

def one (s : BaseData (K × Bool)) :=
  s.1.any Prod.snd && !(hits s.2.1 Prod.snd Prod.snd)

def atPoints (s : More (More G) K) (f : More G (K × Bool) → Bool) :=
  s.2.all fun t => implies (one t.1) (f t)

def inside (s : BaseData (K × Bool)) (p : K → Bool) :=
  meets s (p ∘ Prod.fst) Prod.snd

def escapes (s : BaseData (K × Bool)) (b : Bool) :=
  let outside := fun x : K × Bool => !x.2
  hits s.2.2.1 Prod.snd outside || (b && hits s.2.2.2 outside Prod.snd)

def reachesTest (s : More BaseData K) (b : Bool) (p q : K → Bool) :=
  s.2.all fun t => implies (inside t p) (implies (!(escapes t b)) (inside t q))

def prior (s : More BaseData K) (p q : K → Bool) :=
  !(meets s.1 p q) && reachesTest s false p q

def project (s : More (More BaseData) K) : More BaseData K :=
  (s.1,s.2.map Prod.fst)

variable [DecidableEq I]

theorem any_eq (e : K → I) (s : BaseData K) (p : I → Bool) :
    s.1.any (p ∘ e) = occupied (baseRead e s) p := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,occupied,decide_eq_true_eq]
  change _ ↔ ∃ y ∈ (s.1.map e).toFinset, p y = true
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨e x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩),h⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact ⟨x,hx,h⟩

theorem hits_eq (e : K → I) (xs : List (K × K)) (p q : I → Bool) :
    hits xs (p ∘ e) (q ∘ e) = incident (xs.map (Raw.relabel e)).toFinset p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [hits,List.any_eq_true,Bool.and_eq_true,incident,decide_eq_true_eq,List.mem_toFinset]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨Raw.relabel e x,List.mem_map.mpr ⟨x,hx,rfl⟩,h⟩
  · rintro ⟨y,hy,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx,h⟩

theorem meets_eq (e : K → I) (s : BaseData K) (p q : I → Bool) :
    meets s (p ∘ e) (q ∘ e) = overlap (baseRead e s) p q :=
  any_eq e s (fun i => p i && q i)

theorem one_eq (e : K → I) (s : BaseData (K × Bool)) :
    one s = singletonBit (baseRead (marked e) s) := by
  apply Bool.eq_iff_iff.mpr
  rw [one,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,singletonBit,decide_eq_true_eq]
  exact and_congr (Bool.eq_iff_iff.mp (any_eq (marked e) s Prod.snd))
    (not_congr (Bool.eq_iff_iff.mp (hits_eq (marked e) s.2.1 Prod.snd Prod.snd)))

theorem atPoints_eq [DecidableEq (F ((I × Bool) × Bool))]
    (e : K → I) (d : More G (K × Bool) → Next F (I × Bool))
    (s : More (More G) K) (first : ∀ t, (d t).1 = baseRead (marked e) t.1)
    {f : More G (K × Bool) → Bool} {g : Next F (I × Bool) → Bool}
    (ok : ∀ t, f t = g (d t)) :
    atPoints (G := G) s f = points (moreRead (G := More G) (F := Next F) e d s) g := by
  apply Bool.eq_iff_iff.mpr
  simp only [atPoints,List.all_eq_true,implies_iff,one_eq e,ok,points,decide_eq_true_eq,
    moreRead,List.mem_toFinset,List.forall_mem_map,first]

theorem inside_eq (e : K → I) (s : BaseData (K × Bool)) (p : I → Bool) :
    inside s (p ∘ e) = insideCut (baseRead (marked e) s) p :=
  meets_eq (marked e) s (p ∘ Prod.fst) Prod.snd

private theorem outside_eq (x : Bool) : (!x) = decide (¬ x = true) := by cases x <;> rfl

theorem escapes_eq (e : K → I) (s : BaseData (K × Bool)) (b : Bool) :
    escapes s b = escapeBit (baseRead (marked e) s) b := by
  let out := fun x : I × Bool => !x.2
  have a := hits_eq (marked e) s.2.2.1 Prod.snd out
  have c := hits_eq (marked e) s.2.2.2 out Prod.snd
  apply Bool.eq_iff_iff.mpr
  simp only [escapes,Bool.or_eq_true,Bool.and_eq_true,escapeBit,decide_eq_true_eq,
    ← outside_eq]
  exact or_congr (Bool.eq_iff_iff.mp a) (and_congr Iff.rfl (Bool.eq_iff_iff.mp c))

theorem reachesTest_eq (e : K → I) (s : More BaseData K) (b : Bool) (p q : I → Bool) :
    reachesTest s b (p ∘ e) (q ∘ e) = path (readOne e s) b p q := by
  apply Bool.eq_iff_iff.mpr
  simp only [reachesTest,List.all_eq_true,implies_iff,Bool.not_eq_true',Bool.eq_false_iff,
    inside_eq e,escapes_eq e,path,decide_eq_true_eq,readOne,moreRead,
    List.mem_toFinset,List.forall_mem_map]

theorem prior_eq (e : K → I) (s : More BaseData K) (p q : I → Bool) :
    prior s (p ∘ e) (q ∘ e) = beforeBit (readOne e s) p q := by
  apply Bool.eq_iff_iff.mpr
  rw [prior,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    meets_eq e,reachesTest_eq e,beforeBit,decide_eq_true_eq] <;> rfl

theorem project_eq (e : K → I) (s : More (More BaseData) K) :
    readOne e (project s) = cut (readTwo e s) := by
  refine Prod.ext rfl ?_
  ext u
  simp only [project,readOne,readTwo,moreRead,cut,List.mem_toFinset,List.map_map,
    Finset.mem_image]
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact ⟨readOne (marked e) t,List.mem_map.mpr ⟨t,ht,rfl⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨t,ht,rfl⟩

end HasseJump.Clique.Verifier.Sparse.Dense.Reader.Wire.Tests
