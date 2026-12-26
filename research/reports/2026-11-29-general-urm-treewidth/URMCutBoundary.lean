import URMCutSafety

namespace URMForestLift.Reduction.Cut
variable {B C I V J U : Type} (N : Net I V) (p : B → V)

def Fibre (t : Score) (d : I → Bool) (a : B → Bool) :=
  ∃ f, Paint N t d f ∧ ∀ x, f (p x) = a x

abbrev Signature (B : Type) := Score → (B → Bool) → Prop

/-- The only information about the interior that will be compared. -/
def cuts : Signature B := fun t => Fibre N p t (fun _ => false)

theorem solid (t : Score) (f : V → Bool) :
    Paint N t (fun _ => false) f ↔
      ∀ i, N.used i → t ≤ N.score i → f (N.pair i).1 = f (N.pair i).2 := by
  simp only [Paint,ite_self,delta,flip_zero]

abbrev reaches (t : Score) := Path N.pair (fun i => N.used i ∧ t ≤ N.score i)

theorem cuts_iff (t : Score) (a : B → Bool) :
    cuts N p t a ↔ ∀ x y, reaches N t (p x) (p y) → a x = a y := by
  classical
  constructor
  · rintro ⟨f,hf,ha⟩ x y path
    rw [← ha x,← ha y]
    exact constant_on f (fun i hi => (solid N t f).mp hf i hi.1 hi.2) path
  · intro h
    let f := fun v => decide (∃ x, a x = true ∧ reaches N t (p x) v)
    refine ⟨f,(solid N t f).mpr ?_,?_⟩
    · intro i hi le
      have e : reaches N t (N.pair i).1 (N.pair i).2 := direct i ⟨hi,le⟩
      apply decide_eq_decide.mpr
      exact ⟨fun ⟨x,hx,r⟩ => ⟨x,hx,r.trans e⟩,
        fun ⟨x,hx,r⟩ => ⟨x,hx,r.trans (reversePath e)⟩⟩
    · intro x
      apply Bool.eq_iff_iff.mpr
      simp only [f,decide_eq_true_eq]
      exact ⟨fun ⟨y,hy,r⟩ => (h y x r).symm.trans hy,fun hx => ⟨x,hx,.refl⟩⟩

theorem reaches_iff (t : Score) (x y : B) :
    reaches N t (p x) (p y) ↔ ∀ a, cuts N p t a → a x = a y := by
  classical
  refine ⟨fun path a h => (cuts_iff N p t a).mp h x y path,?_⟩
  intro h
  let a := fun i => decide (reaches N t (p x) (p i))
  have ha : cuts N p t a := (cuts_iff N p t a).mpr fun i j e =>
    decide_eq_decide.mpr ⟨fun r => r.trans e,fun r => r.trans (reversePath e)⟩
  exact of_decide_eq_true ((h a ha).symm.trans (show a x = true from
    decide_eq_true Relation.ReflTransGen.refl))

theorem cuts_eq (M : Net J U) (q : B → U) :
    cuts N p = cuts M q ↔
    ∀ t x y, reaches N t (p x) (p y) ↔ reaches M t (q x) (q y) := by
  constructor
  · intro eq t x y
    rw [reaches_iff N p t x y,reaches_iff M q t x y,eq]
  · intro eq
    funext t a
    apply propext
    rw [cuts_iff,cuts_iff]
    simp only [eq]

theorem restrict (M : Net J U) (q : B → U) (eq : cuts N p = cuts M q) (e : C → B) :
    cuts N (p ∘ e) = cuts M (q ∘ e) :=
  (cuts_eq ..).mpr fun t x y => (cuts_eq ..).mp eq t (e x) (e y)

def add (a b : B → Bool) := fun x => flip (a x) (b x)

theorem translate {t : Score} {d : I → Bool} {a : B → Bool} (ha : Fibre N p t d a)
    (b : B → Bool) : Fibre N p t d b ↔ cuts N p t (add a b) := by
  obtain ⟨f,hf,fa⟩ := ha
  constructor
  · rintro ⟨g,hg,gb⟩
    refine ⟨add f g,?_,fun x => by simp only [add,fa,gb]⟩
    intro i hi le
    unfold add
    rw [delta_add,hf i hi le,hg i hi le,ite_self]
    exact (flip_zero _ _).mpr rfl
  · rintro ⟨g,hg,gb⟩
    refine ⟨add f g,?_,?_⟩
    · intro i hi le
      unfold add
      rw [delta_add,hg i hi le,ite_self]
      have z (u : Bool) : flip u false = u := by cases u <;> rfl
      rw [z,hf i hi le]
    · intro x
      change flip (f (p x)) (g (p x)) = b x
      rw [fa x,gb x]
      change flip (a x) (flip (a x) (b x)) = b x
      cases a x <;> cases b x <;> rfl

/-- The next bit at this rank is exactly the strict threshold. -/
def above (t : Score) : Score := toLex ((ofLex t).1,true)

theorem above_iff {t : Score} (sel : (ofLex t).2 = false) (w : Score) :
    above t ≤ w ↔ t < w := by
  rw [Prod.Lex.le_iff',Prod.Lex.lt_iff]
  change ((ofLex t).1 ≤ (ofLex w).1 ∧
    ((ofLex t).1 = (ofLex w).1 → true ≤ (ofLex w).2)) ↔
      (ofLex t).1 < (ofLex w).1 ∨
        (ofLex t).1 = (ofLex w).1 ∧ (ofLex t).2 < (ofLex w).2
  rw [sel]
  rcases lt_trichotomy (ofLex t).1 (ofLex w).1 with h|h|h
  · exact iff_of_true ⟨h.le,fun e => (h.ne e).elim⟩ (.inl h)
  · rw [h]
    cases (ofLex w).2 <;> simp
  · exact iff_of_false (fun k => h.not_ge k.1)
      (fun k => k.elim (not_lt_of_ge h.le) (fun e => h.ne e.1.symm))

theorem flexible {t : Score} (sel : (ofLex t).2 = false) (a : B → Bool) :
    cuts N p (above t) a ↔ ∃ d, Fibre N p t d a := by
  constructor
  · rintro ⟨f,hf,ha⟩
    refine ⟨delta N f,f,?_,ha⟩
    intro i hi le
    split
    · rfl
    next ne =>
      have lt := lt_of_le_of_ne le (Ne.symm ne)
      exact (flip_zero _ _).mpr ((solid N _ f).mp hf i hi ((above_iff sel _).mpr lt))
  · rintro ⟨d,f,hf,ha⟩
    refine ⟨f,(solid N _ f).mpr ?_,ha⟩
    intro i hi ge
    have lt := (above_iff sel _).mp ge
    exact (flip_zero _ _).mp ((hf i hi lt.le).trans (if_neg lt.ne'))

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.solid
#print axioms URMForestLift.Reduction.Cut.cuts_iff
#print axioms URMForestLift.Reduction.Cut.reaches_iff
#print axioms URMForestLift.Reduction.Cut.cuts_eq
#print axioms URMForestLift.Reduction.Cut.restrict
#print axioms URMForestLift.Reduction.Cut.translate
#print axioms URMForestLift.Reduction.Cut.above_iff
#print axioms URMForestLift.Reduction.Cut.flexible
