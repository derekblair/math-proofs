import MathProofs.PosetSharedMiddle.Extension

/-!
# Imposing one comparison

For `¬ b ≤ a`, `Imposed a b h` is `α` with the comparison `a < b` added, closed
transitively:

  `z ≤ w` in the new order iff `z ≤ w`, or `z ≤ a` and `b ≤ w`.

This is the closure `Q` of PR #318's proof. Its linear extensions are exactly the linear
extensions of `α` in which `a` comes before `b` (`down`, `lift`, `down_lift`,
`card_imposed_eq`). Imposing a comparison removes incomparabilities and creates none
(`incomp_of_up`). For the element `b`, every element below `a` that was incomparable
with `b` becomes comparable with it (`incompDeg_up_b_add_le`).
-/

namespace PosetSharedMiddle

universe u

variable {α : Type u} [PartialOrder α]

/-- `α` with the comparison `a < b` imposed (`¬ b ≤ a` is needed for antisymmetry). -/
@[nolint unusedArguments]
def Imposed (_a _b : α) (_h : ¬ _b ≤ _a) : Type u := α

namespace Imposed

variable {a b : α} {h : ¬ b ≤ a}

/-- The identity map into the type synonym. -/
def up : α ≃ Imposed a b h := Equiv.refl α

instance : PartialOrder (Imposed a b h) where
  le z w := up.symm z ≤ up.symm w ∨ (up.symm z ≤ a ∧ b ≤ up.symm w)
  le_refl z := Or.inl le_rfl
  le_trans z w v := by
    rintro (hzw | ⟨hza, hbw⟩) (hwv | ⟨hwa, hbv⟩)
    · exact Or.inl (hzw.trans hwv)
    · exact Or.inr ⟨hzw.trans hwa, hbv⟩
    · exact Or.inr ⟨hza, hbw.trans hwv⟩
    · exact (h (hbw.trans hwa)).elim
  le_antisymm z w := by
    rintro (hzw | ⟨hza, hbw⟩) (hwz | ⟨hwa, hbz⟩)
    · exact up.symm.injective (le_antisymm hzw hwz)
    · exact (h (hbz.trans (hzw.trans hwa))).elim
    · exact (h (hbw.trans (hwz.trans hza))).elim
    · exact (h (hbw.trans hwa)).elim

theorem le_up_iff {z w : α} :
    (up z : Imposed a b h) ≤ up w ↔ z ≤ w ∨ (z ≤ a ∧ b ≤ w) :=
  Iff.rfl

theorem up_le_up {z w : α} (hzw : z ≤ w) : (up z : Imposed a b h) ≤ up w :=
  Or.inl hzw

theorem up_lt_up {z w : α} (hzw : z < w) : (up z : Imposed a b h) < up w :=
  lt_of_le_of_ne (up_le_up hzw.le) (fun e => hzw.ne (up.injective e))

theorem up_a_lt_up_b : (up a : Imposed a b h) < up b := by
  refine lt_of_le_of_ne (Or.inr ⟨le_rfl, le_rfl⟩) (fun e => h ?_)
  exact (up.injective e).symm ▸ le_rfl

/-- An element below `a` lies strictly below `b` once `a < b` is imposed. -/
theorem up_lt_up_b_of_le_a {z : α} (hz : z ≤ a) : (up z : Imposed a b h) < up b :=
  lt_of_le_of_lt (up_le_up hz) up_a_lt_up_b

/-- Imposing a comparison creates no incomparability. -/
theorem incomp_of_up {z w : α} (hzw : Incomp (up z : Imposed a b h) (up w)) : Incomp z w :=
  ⟨fun hle => hzw.1 (up_le_up hle), fun hle => hzw.2 (up_le_up hle)⟩

variable [Fintype α]

instance : Fintype (Imposed a b h) := inferInstanceAs (Fintype α)

/-- The extension of `α` underlying a linear extension of `Imposed a b h`. -/
def down (L : LinExt (Imposed a b h)) : LinExt α :=
  ⟨up.trans L.1, fun _ _ hzw => L.2 (up_lt_up hzw)⟩

theorem down_apply (L : LinExt (Imposed a b h)) (z : α) : (down L).1 z = L.1 (up z) :=
  rfl

theorem down_before_iff (L : LinExt (Imposed a b h)) {z w : α} :
    (down L).Before z w ↔ L.Before (up z) (up w) :=
  Iff.rfl

theorem down_before_a_b (L : LinExt (Imposed a b h)) : (down L).Before a b :=
  L.2 up_a_lt_up_b

theorem down_injective : Function.Injective (down (a := a) (b := b) (h := h)) := by
  intro L M hLM
  apply Subtype.ext
  apply Equiv.ext
  intro z
  exact congrArg (fun N : LinExt α => N.1 (up.symm z)) hLM

/-- A linear extension of `α` with `a` before `b` is a linear extension of the imposed
order. -/
def lift (L : LinExt α) (hab : L.Before a b) : LinExt (Imposed a b h) := by
  refine ⟨up.symm.trans L.1, fun z w hzw => ?_⟩
  change L.1 (up.symm z) < L.1 (up.symm w)
  have hne : up.symm z ≠ up.symm w := fun e => hzw.ne (up.symm.injective e)
  rcases hzw.le with hle | ⟨hza, hbw⟩
  · exact L.2 (lt_of_le_of_ne hle hne)
  · exact lt_of_le_of_lt (L.2.monotone hza) (lt_of_lt_of_le hab (L.2.monotone hbw))

theorem down_lift (L : LinExt α) (hab : L.Before a b) : down (lift (h := h) L hab) = L :=
  rfl

/-- The linear extensions of the imposed order correspond to those of `α` with `a`
before `b`, preserving every event. -/
theorem card_imposed_eq (E : LinExt α → Prop) :
    Nat.card {L : LinExt (Imposed a b h) // E (down L)} =
      Nat.card {L : LinExt α // L.Before a b ∧ E L} := by
  apply Nat.card_congr
  refine
    { toFun := fun L => ⟨down L.1, down_before_a_b L.1, L.2⟩
      invFun := fun L => ⟨lift L.1 L.2.1, by simpa only [down_lift] using L.2.2⟩
      left_inv := fun L => Subtype.ext (down_injective (down_lift (down L.1) (down_before_a_b L.1)))
      right_inv := fun L => Subtype.ext (down_lift L.1 L.2.1) }

theorem card_linExt_imposed :
    Nat.card (LinExt (Imposed a b h)) = Nat.card {L : LinExt α // L.Before a b} := by
  have e := card_imposed_eq (a := a) (b := b) (h := h) (fun _ => True)
  simp only [and_true] at e
  rw [← e]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)).symm

/-- Imposing a comparison does not increase incomparability degrees. -/
theorem incompDeg_up_le (z : α) : incompDeg (up z : Imposed a b h) ≤ incompDeg z := by
  unfold incompDeg
  refine Nat.card_le_card_of_injective
    (fun w : {w : Imposed a b h // Incomp (up z) w} =>
      (⟨up.symm w.1, incomp_of_up (by rw [Equiv.apply_symm_apply]; exact w.2)⟩ :
        {w : α // Incomp z w})) ?_
  intro w₁ w₂ e
  have e' := congrArg Subtype.val e
  exact Subtype.ext (up.symm.injective e')

/-- The degree budget of the middle anchor: an element below `a` that is incomparable
with `b` stops being incomparable with `b`. So these elements and the incomparabilities
of `b` that remain together number at most `π(b)`. -/
theorem incompDeg_up_b_add_le :
    incompDeg (up b : Imposed a b h) + Nat.card {w : α // w ≤ a ∧ Incomp b w} ≤
      incompDeg b := by
  classical
  unfold incompDeg
  have hdisj : Disjoint (fun w : α => Incomp (up b : Imposed a b h) (up w))
      (fun w : α => w ≤ a ∧ Incomp b w) := by
    rw [Pi.disjoint_iff]
    intro w
    rw [Prop.disjoint_iff]
    rintro ⟨hQ, hwa, -⟩
    exact hQ.2 (up_lt_up_b_of_le_a hwa).le
  have hsub : Nat.card {w : α // Incomp (up b : Imposed a b h) (up w) ∨ (w ≤ a ∧ Incomp b w)} ≤
      Nat.card {w : α // Incomp b w} := by
    refine Nat.card_le_card_of_injective
      (fun w => (⟨w.1, w.2.elim incomp_of_up And.right⟩ : {w : α // Incomp b w})) ?_
    intro w₁ w₂ e
    have e' := congrArg Subtype.val e
    exact Subtype.ext e'
  rw [Nat.card_congr (subtypeOrEquiv _ _ hdisj), Nat.card_sum] at hsub
  have hQ : Nat.card {w : Imposed a b h // Incomp (up b) w} =
      Nat.card {w : α // Incomp (up b : Imposed a b h) (up w)} :=
    Nat.card_congr (up.symm.subtypeEquiv fun _ => Iff.rfl)
  omega

end Imposed

end PosetSharedMiddle
