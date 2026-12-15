import Lean
namespace CompressedMaxAudit
theorem orientation_along_incomp {A : Type} (lt : A → A → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (x y z : A) (hx : lt x z) (comp : lt y z ∨ lt z y)
    (incomp : ¬ lt x y) : lt y z := by
  rcases comp with a | b
  · exact a
  · exact False.elim (incomp (trans x z y hx b))

theorem orientation_along_incomp_dual {A : Type} (lt : A → A → Prop)
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (x y z : A) (hx : lt z x) (comp : lt y z ∨ lt z y)
    (incomp : ¬ lt y x) : lt z y := by
  rcases comp with a | b
  · exact False.elim (incomp (trans y z x a hx))
  · exact b

def precedes {d : Nat} (a b : Fin d → Nat) : Prop := ∀ i, a i < b i
def incomparable {d : Nat} (a b : Fin d → Nat) : Prop :=
  ¬ precedes a b ∧ ¬ precedes b a

theorem active_point_inc {d : Nat} {k : Fin d} (a b : Fin d → Nat)
    (sw : a k < b k) :
    incomparable a b ↔ ¬ (∀ i, i ≠ k → a i < b i) := by
  constructor
  · intro h h2
    apply h.1
    intro i
    by_cases hi : i=k
    · simpa [hi] using sw
    · exact h2 i hi
  · intro h
    constructor
    · intro pre
      exact h (fun i _ => pre i)
    · intro pre
      have hh := pre k
      omega

theorem no_crossing_box {d : Nat} (a aHi bLo b : Fin d → Nat)
    (hi : ∀ i, a i ≤ aHi i) (gap : precedes aHi bLo) (lo : ∀ i, bLo i ≤ b i) :
    precedes a b := by
  intro i
  have x := hi i
  have y := gap i
  have z := lo i
  omega

theorem interpolation_net_one (old new before after : Int)
    (removed : old=1) (insert : new=0) (diff : after=before-old+new) :
    after = before-1 := by omega

theorem interpolation_net_zero (old new before after : Int)
    (removed : old=1) (insert : new=1) (diff : after=before-old+new) :
    after = before := by omega
end CompressedMaxAudit
#print axioms CompressedMaxAudit.orientation_along_incomp
#print axioms CompressedMaxAudit.active_point_inc
#print axioms CompressedMaxAudit.no_crossing_box
#print axioms CompressedMaxAudit.interpolation_net_one
