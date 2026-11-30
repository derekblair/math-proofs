import Mathlib

namespace TwoSidedAnchors
variable {V : Type*} [DecidableEq V]

def valid (R : V → V → Prop) (r : V → ℕ) :=
  ∀ x y, R x y → r x < r y

theorem exchange {R : V → V → Prop} {r : V → ℕ} {u v : V}
    (hirr : ∀ x, ¬ R x x) (h : valid R r)
    (order : r u < r v)
    (post : ∀ y, R u y → r v < r y)
    (pre : ∀ x, R x v → r x < r u) :
    valid R (r ∘ Equiv.swap u v) := by
  intro x y xy
  have hxy := h x y xy
  simp only [Function.comp_apply]
  by_cases hx : x=u
  · subst x
    have hyu : y ≠ u := fun e => hirr u (e ▸ xy)
    have hyv : y ≠ v := fun e => Nat.lt_irrefl _ (post v (e ▸ xy))
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hyu hyv]
    exact post y xy
  · by_cases hxv : x=v
    · subst x
      have hyu : y ≠ u := fun e => (Nat.lt_asymm order) (h v u (e ▸ xy))
      have hyv : y ≠ v := fun e => hirr v (e ▸ xy)
      rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hyu hyv]
      exact order.trans hxy
    · rw [Equiv.swap_apply_of_ne_of_ne hx hxv]
      by_cases hy : y=u
      · subst y
        rw [Equiv.swap_apply_left]
        exact hxy.trans order
      · by_cases hyv : y=v
        · subst y
          rw [Equiv.swap_apply_right]
          exact pre x xy
        · rwa [Equiv.swap_apply_of_ne_of_ne hy hyv]

/-- No exclusive later-outgoing or earlier-incoming anchor is in the
forbidden rank order. Factorization through anchors suffices for the
full exchange, not only for constraints involving anchors. -/
theorem clear_anchors {R : V → V → Prop} {r : V → ℕ} {u v : V}
    {A : V → Prop} (hirr : ∀ x, ¬ R x x) (h : valid R r)
    (order : r u < r v)
    (out : ∀ y, R u y → ∃ a, A a ∧ R u a ∧ (a=y ∨ R a y))
    (inc : ∀ x, R x v → ∃ a, A a ∧ R a v ∧ (a=x ∨ R x a))
    (clearOut : ∀ a, A a → R u a → ¬ R v a → r v < r a)
    (clearIn : ∀ a, A a → R a v → ¬ R a u → r a < r u) :
    valid R (r ∘ Equiv.swap u v) := by
  apply exchange hirr h order
  · intro y hy
    obtain ⟨a,hA,ha,hend⟩ := out y hy
    have hpre : r v < r a := by
      by_cases hv : R v a
      · exact h v a hv
      · exact clearOut a hA ha hv
    rcases hend with rfl|hh
    · exact hpre
    · exact hpre.trans (h a y hh)
  · intro x hx
    obtain ⟨a,hA,ha,hend⟩ := inc x hx
    have hpost : r a < r u := by
      by_cases hu : R a u
      · exact h a u hu
      · exact clearIn a hA ha hu
    rcases hend with rfl|hh
    · exact hpost
    · exact (h x a hh).trans hpost

theorem single_rare_blocker_contradiction
    (win loss blocked rare total : ℕ)
    (split : win+loss=total) (inject : win≤loss+blocked)
    (majority : 2*total<3*win) (subevent : blocked≤rare) (rarity : 3*rare<total) :
    False := by omega

#print axioms exchange
#print axioms clear_anchors
#print axioms single_rare_blocker_contradiction
end TwoSidedAnchors
