import MathProofs.HasseJump.ExtremaView

/-! # Inserting a previously absent rectangle

A horizontal arc forces its tail to maximize the source colour and its
head to minimize the target colour. Both witnesses must be unique.
-/
namespace HasseJump.Extrema
open Finset Sheets
open scoped Classical
noncomputable section

variable {V K : Type} {E S : Arcs V} {f : V → ℕ} {x y : V} {U W : Finset V}

def Good (E : Arcs V) (f : V → ℕ) :=
  (∀ x y, E x y → f x ≤ f y) ∧ OutOk (tied E f) ∧ InOk (tied E f)

theorem good_iff : Good E f ↔ Legal (fun _ _ => True) E f := by
  simp only [Good,Legal,Checks,and_true]

theorem tie {a b : V} : tied E f a b = true ↔ E a b = true ∧ f a = f b := by
  simp only [tied,Bool.and_eq_true,decide_eq_true_eq]

theorem good_sub {D : Arcs V} (h : Good D f) (s : ∀ a b, E a b → D a b) : Good E f := by
  have sub (a b) (e : tied E f a b = true) : tied D f a b = true :=
    tie.mpr ⟨s _ _ (tie.mp e).1,(tie.mp e).2⟩
  exact ⟨fun a b e => h.1 a b (s a b e),
    fun a b c e d => h.2.1 a b c (sub _ _ e) (sub _ _ d),
    fun a b c e d => h.2.2 a b c (sub _ _ e) (sub _ _ d)⟩

variable [DecidableEq V]

def fill (E : Arcs V) (U W : Finset V) : Arcs V :=
  fun a b => E a b || decide (a ∈ U ∧ b ∈ W)

theorem filled {a b : V} :
    fill E U W a b = true ↔ E a b = true ∨ a ∈ U ∧ b ∈ W := by
  simp only [fill,Bool.or_eq_true,decide_eq_true_eq]

theorem old (h : Good (fill E U W) f) : Good E f :=
  good_sub h (fun _ _ e => filled.mpr (.inl e))

theorem strict_fill (h : ∀ a ∈ U, ∀ b ∈ W, f a < f b) :
    (Good (fill E U W) f ↔ Good E f) ∧ tied (fill E U W) f = tied E f := by
  have eq : tied (fill E U W) f = tied E f := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    rw [tie,tie,filled]
    constructor
    · rintro ⟨e|⟨u,v⟩,t⟩
      · exact ⟨e,t⟩
      · exact ((h _ u _ v).ne t).elim
    · exact fun t => ⟨.inl t.1,t.2⟩
  refine ⟨⟨old,fun g => ?_⟩,eq⟩
  rw [Good,eq]
  refine ⟨fun a b e => ?_,g.2⟩
  rcases filled.mp e with e|⟨u,v⟩
  · exact g.1 a b e
  · exact (h a u b v).le

def Clear (E : Arcs V) (U W : Finset V) (f : V → ℕ) :=
  Ready U true f (Vacant (tied E f) true) ∧ Ready W false f (Vacant (tied E f) false)

theorem clear_of_fill (bx : Best U true f x) (by' : Best W false f y) (eq : f x = f y)
    (fresh : ∀ a ∈ U, ∀ b ∈ W, E a b = false) (h : Good (fill E U W) f) :
    Clear E U W f := by
  have forced {a b} (u : Best U true f a) (v : Best W false f b) :
      tied (fill E U W) f a b = true :=
    tie.mpr ⟨filled.mpr (.inr ⟨u.1,v.1⟩),(u.eq bx).trans (eq.trans (by'.eq v))⟩
  have keep {a b} (t : tied E f a b = true) : tied (fill E U W) f a b = true :=
    tie.mpr ⟨filled.mpr (.inl (tie.mp t).1),(tie.mp t).2⟩
  constructor
  · intro a u
    refine ⟨fun b => Bool.eq_false_iff.mpr fun z => ?_,
      fun _ w => h.2.2 _ _ _ (forced w by') (forced u by')⟩
    have e : b = y := h.2.1 _ _ _ (keep z) (forced u by')
    subst b
    exact Bool.eq_false_iff.mp (fresh a u.1 y by'.1) (tie.mp z).1
  · intro b v
    refine ⟨fun a => Bool.eq_false_iff.mpr fun z => ?_,
      fun _ w => h.2.1 _ _ _ (forced bx w) (forced bx v)⟩
    have e : a = x := h.2.2 _ _ _ (keep z) (forced bx v)
    subst a
    exact Bool.eq_false_iff.mp (fresh x bx.1 b v.1) (tie.mp z).1

theorem clear_fill (bx : Best U true f x) (by' : Best W false f y) (eq : f x = f y)
    (ok : Clear E U W f) (h : Good E f) :
    Good (fill E U W) f ∧ tied (fill E U W) f = addArc (tied E f) x y := by
  have bounds (a) (u : a ∈ U) (b) (v : b ∈ W) : f a ≤ f x ∧ f y ≤ f b :=
    ⟨bx.2 a u,by'.2 b v⟩
  have sel : tied (fill E U W) f = addArc (tied E f) x y := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    rw [tie,filled,addArc_true,tie]
    constructor
    · rintro ⟨e|⟨u,v⟩,t⟩
      · exact .inl ⟨e,t⟩
      · obtain ⟨l,r⟩ := bounds a u b v
        exact .inr ⟨(ok.1 x bx).2 _ (bx.of_eq u (by omega)),
          (ok.2 y by').2 _ (by'.of_eq v (by omega))⟩
    · rintro (e|⟨rfl,rfl⟩)
      · exact ⟨.inl e.1,e.2⟩
      · exact ⟨.inr ⟨bx.1,by'.1⟩,eq⟩
  refine ⟨?_,sel⟩
  rw [Good,sel]
  refine ⟨fun a b e => ?_,outOk_addArc h.2.1 (ok.1 x bx).1,inOk_addArc h.2.2 (ok.2 y by').1⟩
  rcases filled.mp e with e|⟨u,v⟩
  · exact h.1 _ _ e
  · obtain ⟨l,r⟩ := bounds a u b v
    omega

theorem added_card [Fintype V] (v : S x y = false) :
    cardRel (addArc S x y) = cardRel S + 1 := by
  have ins : arcsOf (addArc S x y) = insert (x,y) (arcsOf S) := by
    ext ⟨a,b⟩
    simp only [mem_arcsOf,addArc_true,mem_insert,Prod.ext_iff]
    exact Or.comm
  have absent : (x,y) ∉ arcsOf S := fun e => Bool.eq_false_iff.mp v (mem_arcsOf.mp e)
  unfold cardRel
  rw [ins,card_insert_of_notMem absent]

def close (i j : K) (s : View K) : View K :=
  (s.1,fun p => s.2 p ∧ p ≠ (i,true) ∧ p ≠ (j,false))

variable [DecidableEq K] [Nonempty V] {A : Finset V} {c : V → K} {i j : K}

theorem close_view (bx : Best (group A c i) true f x) (by' : Best (group A c j) false f y) :
    view A c (addArc S x y) f = close i j (view A c S f) := by
  refine Prod.ext rfl (funext fun p => propext ?_)
  change (p ∈ pins A c ∧ unused A c (addArc S x y) f p) ↔
    (p ∈ pins A c ∧ unused A c S f p) ∧ p ≠ (i,true) ∧ p ≠ (j,false)
  have ax := (mem_filter.mp bx.1).2
  have ay := (mem_filter.mp by'.1).2
  have off {a : V} (ha : a ∈ group A c p.1) (u : p ≠ (i,true)) (v : p ≠ (j,false)) :
      Vacant (addArc S x y) p.2 a ↔ Vacant S p.2 a := by
    have e := (mem_filter.mp ha).2
    rcases p with ⟨k,d⟩
    cases d
    · have ne : a ≠ y := fun t => v (Prod.ext (e.symm.trans ((congrArg c t).trans ay)) rfl)
      simp [Vacant,addArc,ne]
    · have ne : a ≠ x := fun t => u (Prod.ext (e.symm.trans ((congrArg c t).trans ax)) rfl)
      simp [Vacant,addArc,ne]
  have same (u : p ≠ (i,true)) (v : p ≠ (j,false)) :
      unused A c (addArc S x y) f p ↔ unused A c S f p :=
    ready_same (Subset.refl _) (fun _ _ _ _ => Iff.rfl) (fun _ ha => off ha u v)
  constructor
  · rintro ⟨m,h⟩
    have u : p ≠ (i,true) := by
      rintro rfl
      have bad : addArc S x y x y = false := (h x bx).1 y
      simp [addArc] at bad
    have v : p ≠ (j,false) := by
      rintro rfl
      have bad : addArc S x y x y = false := (h y by').1 x
      simp [addArc] at bad
    exact ⟨⟨m,(same u v).mp h⟩,u,v⟩
  · rintro ⟨⟨m,h⟩,u,v⟩
    exact ⟨m,(same u v).mpr h⟩

end
end HasseJump.Extrema
