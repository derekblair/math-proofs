import Mathlib

namespace EGThreeDefects

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A walk in a two-coloured graph is even exactly when its endpoints agree. -/
theorem walk_length_mod_two (c : V → Bool)
    (hc : ∀ ⦃a b : V⦄, G.Adj a b → c a ≠ c b)
    {a b : V} (p : G.Walk a b) :
    p.length % 2 = (if c a = c b then 0 else 1) := by
  induction p with
  | nil => simp
  | @cons x y z e q ih =>
    have hxy : c x ≠ c y := hc e
    rw [SimpleGraph.Walk.length_cons]
    cases hx : c x <;> cases hy : c y <;> cases hz : c z <;>
      simp [hx, hy, hz] at hxy ih ⊢ <;> omega

private theorem ne_positive_pow_two_of_mod_two_eq_one
    (m k : ℕ) (hodd : m % 2 = 1) (hk : 0 < k) :
    m ≠ 2 ^ k := by
  intro h
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ] at h
    omega

/-- Same-colour cap: closing an old walk with a single new edge is nondyadic. -/
theorem same_color_cap_length_not_dyadic (c : V → Bool)
    (hc : ∀ ⦃a b : V⦄, G.Adj a b → c a ≠ c b)
    {a b : V} (h : c a = c b) (p : G.Walk a b)
    (k : ℕ) (hk : 0 < k) : p.length + 1 ≠ 2 ^ k := by
  have hp : p.length % 2 = 0 := by
    simpa [h] using walk_length_mod_two c hc p
  exact ne_positive_pow_two_of_mod_two_eq_one (p.length + 1) k (by omega) hk

/-- Opposite-colour double: the length across both copies and one join is nondyadic. -/
theorem opposite_color_double_length_not_dyadic (c : V → Bool)
    (hc : ∀ ⦃a b : V⦄, G.Adj a b → c a ≠ c b)
    {a b : V} (h : c a ≠ c b) (p q : G.Walk a b)
    (k : ℕ) (hk : 0 < k) : p.length + q.length + 1 ≠ 2 ^ k := by
  have hp : p.length % 2 = 1 := by
    simpa [h] using walk_length_mod_two c hc p
  have hq : q.length % 2 = 1 := by
    simpa [h] using walk_length_mod_two c hc q
  exact ne_positive_pow_two_of_mod_two_eq_one (p.length + q.length + 1) k
    (by omega) hk

#print axioms EGThreeDefects.walk_length_mod_two
#print axioms EGThreeDefects.same_color_cap_length_not_dyadic
#print axioms EGThreeDefects.opposite_color_double_length_not_dyadic

end EGThreeDefects
