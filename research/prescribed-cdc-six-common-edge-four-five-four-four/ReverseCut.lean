import Std.Tactic

namespace BackwardProfile

theorem demand_equivalence (a b x y : Nat) (ha : a ≤ 4) (hb : b ≤ 4) :
    (a ≤ min 4 (min x (1+y)) ∧ b ≤ min 4 (min y (1+x))) ↔
      (max a (b-1) ≤ x ∧ max b (a-1) ≤ y) := by omega

theorem upper_twig_sound (a b r s t u T U : Nat)
    (ha : a ≤ 4) (hb : b ≤ 4) (ht : t ≤ T) (hu : u ≤ U)
    (h : a ≤ min 4 (min (r+t) (1+s+u)) ∧
         b ≤ min 4 (min (s+u) (1+r+t))) :
    (max a (b-1) - T ≤ r) ∧ (max b (a-1) - U ≤ s) := by omega

universe u
variable {P : Type u}

def BranchJoin (add : P → P → P) (L R τ : P → P)
    (A B : P → Prop) (z : P) : Prop :=
  ∃ x y, A x ∧ B y ∧ (z = add (L x) (R y) ∨ z = τ (add (L x) (R y)))

def Pullback (add : P → P → P) (L R τ : P → P)
    (B M : P → Prop) (x : P) : Prop :=
  ∀ y, B y → M (add (L x) (R y)) ∧ M (τ (add (L x) (R y)))

theorem fork_subset_exact
    (add : P → P → P) (L R τ : P → P)
    (A B M : P → Prop) :
    (∀ z, BranchJoin add L R τ A B z → M z) ↔
      (∀ x, A x → Pullback add L R τ B M x) := by
  constructor
  · intro h x hx y hy
    exact ⟨h _ ⟨x,y,hx,hy,Or.inl rfl⟩,h _ ⟨x,y,hx,hy,Or.inr rfl⟩⟩
  · intro h z hz
    obtain ⟨x,y,hx,hy,hz⟩ := hz
    rcases hz with hz|hz <;> subst z
    · exact (h x hx y hy).1
    · exact (h x hx y hy).2

theorem use_lower_twig
    (add : P → P → P) (L R τ : P → P)
    (B B' M : P → Prop) (small : ∀ y, B' y → B y) (x : P) :
    Pullback add L R τ B M x → Pullback add L R τ B' M x :=
  fun h y hy => h y (small y hy)

end BackwardProfile

#print axioms BackwardProfile.demand_equivalence
#print axioms BackwardProfile.upper_twig_sound
#print axioms BackwardProfile.fork_subset_exact
#print axioms BackwardProfile.use_lower_twig
