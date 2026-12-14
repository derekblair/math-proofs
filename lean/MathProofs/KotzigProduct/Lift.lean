import MathProofs.KotzigProduct.Attachment
import MathProofs.KotzigProduct.Digits

/-! Separate vertices and directed edges by their reduction, then their high digit. -/
namespace KotzigProduct
open Function SimpleGraph

noncomputable section
variable {A V : Type*} {m q : ℕ} [NeZero m] [NeZero q]
variable (S : SimpleGraph A) (T : SimpleGraph V) (g : A → ZMod q) (f : V → ZMod m)
  (r : V) (a : ZMod q → A) (p : Equiv.Perm (ZMod q))

def label : Vertex A (ZMod q) r → ZMod (m * q)
  | .inl x => high m q (g x)
  | .inr (i,v) => digit q (f v.val - f r) + high m q (level T r (g ∘ a) p i v.val)

theorem label_place (i : ZMod q) (v : V) :
    label T g f r a p (place r a i v) =
      digit q (f v - f r) + high m q (level T r (g ∘ a) p i v) := by
  by_cases h : v = r
  · subst v
    simp [label, digit, level]
  · rw [place_other a i h]; rfl

theorem low_label (x : Vertex A (ZMod q) r) :
    low m q (label T g f r a p x) = f (base r x) - f r := by
  rcases x with x | ⟨i,v⟩ <;> simp [base, label]

variable {g f} in
theorem label_injective (hg : Injective g) (hf : Injective f) :
    Injective (label T g f r a p) := by
  intro x y e
  have eq := congrArg (low m q) e
  rw [low_label, low_label] at eq
  have h := hf (sub_left_injective eq)
  rcases x with x | ⟨i,v⟩ <;> rcases y with y | ⟨j,w⟩
  · exact congrArg Sum.inl (hg (high_injective m q e))
  · exact (w.property h.symm).elim
  · exact (v.property h).elim
  · have vw : v = w := Subtype.ext h
    subst w
    simp only [label] at e
    have ij := level_injective T (g ∘ a) p v.property
      (high_injective m q (add_left_cancel e))
    rw [ij]

def lifted := diff (attach S T r a) (label T g f r a p) ∘ liftDart S T r a

theorem lifted_core (d : S.Dart) :
    lifted S T g f r a p (.inl d) = high m q (diff S g d) := by
  rw [diff, map_sub]; rfl

/-- The first term is constant across copies, including any carry. -/
theorem lifted_copy (d : T.Dart) (i : ZMod q) :
    lifted S T g f r a p (.inr (i,d)) =
      digit q (f d.snd - f r) - digit q (f d.fst - f r) +
        high m q (level T r (g ∘ a) p i d.snd - level T r (g ∘ a) p i d.fst) := by
  change label T g f r a p (place r a i d.snd) -
    label T g f r a p (place r a i d.fst) = _
  rw [label_place, label_place, map_sub]
  abel

theorem low_copy (d : T.Dart) (i : ZMod q) :
    low m q (lifted S T g f r a p (.inr (i,d))) = diff T f d := by
  rw [lifted_copy, map_add, map_sub, low_high, low_digit, low_digit, diff]
  abel

variable {S T g f p} in
theorem lifted_injective (ht : T.IsTree) (hg : Rho S g) (hf : Rho T f) (odd : Odd q)
    (w : Equiv.Perm (ZMod q)) (hw : ∀ i, w i = p i - g (a i)) :
    Injective (lifted S T g f r a p) := by
  rintro (d | ⟨i,d⟩) (e | ⟨j,e⟩) h
  · rw [lifted_core, lifted_core] at h
    exact congrArg Sum.inl (hg.distinct (high_injective m q h))
  · have red := congrArg (low m q) h
    rw [lifted_core, low_high, low_copy] at red
    exact (diff_ne hf.injective e red.symm).elim
  · have red := congrArg (low m q) h
    rw [lifted_core, low_high, low_copy] at red
    exact (diff_ne hf.injective d red).elim
  · have red := congrArg (low m q) h
    rw [low_copy, low_copy] at red
    have de := hf.distinct red
    subst e
    rw [lifted_copy, lifted_copy] at h
    have ij := level_diff_injective ht r (g ∘ a) p w hw odd d
      (high_injective m q (add_left_cancel h))
    rw [ij]

end
end KotzigProduct
