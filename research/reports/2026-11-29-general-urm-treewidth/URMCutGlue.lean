import URMCutBoundary

namespace URMForestLift.Reduction.Cut
variable {B I V J U K Z : Type}

/-- The restriction of a painting to two blocks. All requests on live
occurrences can be specified independently, including parallel edges. -/
structure Glue (L : Net I V) (l : B → V) (R : Net J U) (r : B → U)
    (P : Net K Z) (p : B → Z) (i : I → K) (j : J → K) : Prop where
  labels : ∀ (a : I → Bool) (b : J → Bool), ∃ d : K → Bool, (∀ x, L.used x → d (i x) = a x) ∧
    (∀ y, R.used y → d (j y) = b y)
  patch : ∀ t d c, Fibre P p t d c ↔ Fibre L l t (d ∘ i) c ∧ Fibre R r t (d ∘ j) c

/-- Every pair of strict colorings can be adjusted to agree on the
terminals by adding a weak coloring on each side. -/
def Compatible (X Y : Signature B) (t : Score) :=
  ∀ a b, X (above t) a → Y (above t) b → ∃ c, X t (add a c) ∧ Y t (add b c)

variable {L : Net I V} {l : B → V} {R : Net J U} {r : B → U}
    {P : Net K Z} {p : B → Z} {i : I → K} {j : J → K}

theorem fibre_congr {t : Score} {d e : I → Bool} (eq : ∀ x, L.used x → d x = e x)
    {a : B → Bool} (h : Fibre L l t d a) : Fibre L l t e a := by
  obtain ⟨f,hf,ha⟩ := h
  exact ⟨f,fun x hx ge => by rw [← eq x hx]; exact hf x hx ge,ha⟩

theorem Glue.cuts (g : Glue L l R r P p i j) (t : Score) (c : B → Bool) :
    Cut.cuts P p t c ↔ Cut.cuts L l t c ∧ Cut.cuts R r t c :=
  g.patch t (fun _ => false) c

theorem Glue.free (g : Glue L l R r P p i j) {t : Score} (sel : (ofLex t).2 = false)
    (ok : Free L t) (good : Free R t) :
    Free P t ↔ Compatible (Cut.cuts L l) (Cut.cuts R r) t := by
  constructor
  · intro free a b ha hb
    obtain ⟨u,hu⟩ := (flexible L l sel a).mp ha
    obtain ⟨v,hv⟩ := (flexible R r sel b).mp hb
    obtain ⟨d,left,right⟩ := g.labels u v
    obtain ⟨f,hf⟩ := free d
    obtain ⟨hl,hr⟩ := (g.patch t d (f ∘ p)).mp ⟨f,hf,fun _ => rfl⟩
    exact ⟨_,(translate L l hu _).mp (fibre_congr (d := d ∘ i) left hl),
      (translate R r hv _).mp (fibre_congr (d := d ∘ j) right hr)⟩
  · intro compat d
    obtain ⟨f,hf⟩ := ok (d ∘ i)
    obtain ⟨h,hh⟩ := good (d ∘ j)
    have left : Fibre L l t (d ∘ i) (f ∘ l) := ⟨f,hf,fun _ => rfl⟩
    have right : Fibre R r t (d ∘ j) (h ∘ r) := ⟨h,hh,fun _ => rfl⟩
    obtain ⟨c,a,b⟩ := compat _ _ ((flexible L l sel _).mpr ⟨_,left⟩)
      ((flexible R r sel _).mpr ⟨_,right⟩)
    obtain ⟨z,hz,_⟩ := (g.patch t d c).mpr
      ⟨(translate L l left c).mpr a,(translate R r right c).mpr b⟩
    exact ⟨z,hz⟩

theorem Glue.safe (g : Glue L l R r P p i j) (ok : Safe L) (good : Safe R) :
    Safe P ↔ ∀ t : Score, (ofLex t).2 = false →
      Compatible (Cut.cuts L l) (Cut.cuts R r) t :=
  forall_congr' fun t => forall_congr' fun sel => g.free sel (ok t sel) (good t sel)

/-- A safe summary can be used in any later gluing, without an
identification of hidden occurrences or a common tie order. -/
theorem substitute {I' V' J' U' K' Z' : Type}
    {L' : Net I' V'} {l' : B → V'} {R' : Net J' U'} {r' : B → U'}
    {P' : Net K' Z'} {p' : B → Z'} {i' : I' → K'} {j' : J' → K'}
    (g : Glue L l R r P p i j) (g' : Glue L' l' R' r' P' p' i' j')
    (ok : Safe L) (good : Safe R) (ok' : Safe L') (good' : Safe R')
    (left : cuts L l = cuts L' l') (right : cuts R r = cuts R' r') :
    (Safe P ↔ Safe P') ∧ cuts P p = cuts P' p' := by
  constructor
  · rw [g.safe ok good,g'.safe ok' good',left,right]
  · funext t c
    apply propext
    rw [g.cuts,g'.cuts,left,right]

end URMForestLift.Reduction.Cut
#print axioms URMForestLift.Reduction.Cut.fibre_congr
#print axioms URMForestLift.Reduction.Cut.Glue.cuts
#print axioms URMForestLift.Reduction.Cut.Glue.free
#print axioms URMForestLift.Reduction.Cut.Glue.safe
#print axioms URMForestLift.Reduction.Cut.substitute
