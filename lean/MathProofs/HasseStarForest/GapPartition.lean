import MathProofs.HasseStarForest.BucketOrder

namespace HasseStarForest.GapPartition
open AnchorPartition OracleResidue BucketOrder Finset
noncomputable section
open scoped Classical

variable {X A : Type} [Fintype X] [Fintype A] (a : A ↪ X)

local notation "I" => Fin (Fintype.card A + Fintype.card A + 1)

def before (f : Label X) (x : X) := univ.filter fun i => f (a i) < f x
def through (f : Label X) (x : X) := univ.filter fun i => f (a i) ≤ f x

/-- Even indices are gaps, odd indices are occupied by individual anchors. -/
def profile (f : Label X) (x : X) : I :=
  ⟨(before a f x).card + (through a f x).card,
    Nat.lt_succ_of_le (Nat.add_le_add (card_le_univ _) (card_le_univ _))⟩

theorem mono (f : Label X) {x y : X} (h : f x ≤ f y) :
    profile a f x ≤ profile a f y := by
  apply Fin.le_def.mpr
  exact Nat.add_le_add
    (card_le_card (monotone_filter_right _ fun _ _ e => lt_of_lt_of_le e h))
    (card_le_card (monotone_filter_right _ fun _ _ e => le_trans e h))

theorem sorted (f : Label X) : Sorted (profile a f) f :=
  fun _ _ h => lt_of_not_ge fun e => h.not_ge (mono a f e)

theorem strict (f : Label X) {x y : X} (h : f x < f y)
    (ha : x ∈ Set.range a ∨ y ∈ Set.range a) : profile a f x < profile a f y := by
  have l : before a f x ⊆ before a f y :=
    monotone_filter_right _ fun _ _ e => lt_trans e h
  have u : through a f x ⊆ through a f y :=
    monotone_filter_right _ fun _ _ e => le_trans e h.le
  apply Fin.lt_def.mpr
  rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Nat.add_lt_add_of_lt_of_le (card_lt_card ⟨l, fun he =>
      (lt_irrefl _ (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i, h⟩))).2)⟩)
      (card_le_card u)
  · exact Nat.add_lt_add_of_le_of_lt (card_le_card l) (card_lt_card ⟨u, fun he =>
      h.not_ge (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ i, le_rfl⟩))).2⟩)

theorem profile_eq (f g : Label X) : profile a g = profile a f ↔ Sorted (profile a f) g := by
  constructor
  · intro e
    rw [← e]
    exact sorted a g
  intro hs
  funext x
  have h (i : A) : g (a i) < g x ↔ f (a i) < f x := by
    refine ⟨fun e => lt_of_not_ge fun l => ?_, fun e => hs _ _ (strict a f e (.inl ⟨i,rfl⟩))⟩
    rcases l.eq_or_lt with he | hl
    · exact e.ne (congrArg g (f.injective he.symm))
    · exact e.asymm (hs _ _ (strict a f hl (.inr ⟨i,rfl⟩)))
  have u (i : A) : g (a i) ≤ g x ↔ f (a i) ≤ f x := by
    simp only [le_iff_lt_or_eq, h, Equiv.apply_eq_iff_eq]
  have hb : before a g x = before a f x := by ext; simp [before, h]
  have ht : through a g x = through a f x := by ext; simp [through, u]
  exact Fin.ext (congrArg₂ Nat.add (congrArg Finset.card hb) (congrArg Finset.card ht))

variable (r : X → X → Prop)

abbrev Profiles := {b : X → I // (∃ f, profile a f = b) ∧ ∀ x y, r x y → b x ≤ b y}

def partition : LinearExtensions X r ≃ Σ b : Profiles a r, Global b.val r where
  toFun f := ⟨⟨profile a f.val, ⟨f.val, rfl⟩, fun x y e => mono a _ (f.property x y e)⟩,
    f.val, sorted a _, f.property⟩
  invFun p := ⟨p.2.val, p.2.property.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨b, hb, hm⟩, g, hg, hr⟩
    have e : profile a g = b := by
      obtain ⟨f, rfl⟩ := hb
      exact (profile_eq a f g).mpr hg
    subst b
    rfl

theorem count :
    Nat.card (LinearExtensions X r) =
      ∑ b : Profiles a r, ∏ i, Nat.card
        (LinearExtensions (Block b.val i) (fun x y => r x.val y.val)) := by
  rw [Nat.card_congr (partition a r), Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine sum_congr rfl fun b _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact BucketOrder.count _ _ b.property.2

end
end HasseStarForest.GapPartition
