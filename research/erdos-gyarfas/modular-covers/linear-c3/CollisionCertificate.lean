import Mathlib.Data.Nat.Basic

/-! A small soundness kernel for simultaneous collision refinement.
This proves the semantic descent rule, not the concrete array or the
voltage-walk arithmetic for the affine examples. -/

namespace EGCollision

/-- Cyclic successor on a vertex list indexed by a finite ordinal. -/
def next {m : Nat} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A graph has a simple cyclic sequence of dyadic length.
The explicit injectivity distinguishes a simple cycle from a closed walk. -/
def HasSmallDyadicCycle {V : Type*} (adj : V → V → Prop) (b : Nat) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ 2 ^ k ≤ b ∧
    ∃ v : Fin (2 ^ k) → V, Function.Injective v ∧ ∀ i, adj (v i) (v (next i))

/-- The same bound for a formula whose parameters specialize to a graph.
Every row has a valid closed walk throughout its region.
For every collision, another strictly lower rank row contains the same assignment. -/
structure Certificate {X V I : Type*} (adj : X → V → V → Prop) (b : Nat) where
  region : I → X → Prop
  rank : I → Nat
  power : I → Nat
  vertex : (s : I) → X → Fin (2 ^ power s) → V
  minPower : ∀ s, 2 ≤ power s
  maxLength : ∀ s, 2 ^ power s ≤ b
  closes : ∀ s x, region s x → ∀ i, adj x (vertex s x i) (vertex s x (next i))
  collision : ∀ s x, region s x →
    ∀ i j, i ≠ j → vertex s x i = vertex s x j →
      ∃ t, rank t < rank s ∧ region t x

/-- A certificate covers all assignments in every region it proves. -/
theorem Certificate.sound {X V I : Type*} {adj : X → V → V → Prop} {b : Nat}
    (c : Certificate (I := I) adj b) (s : I) (x : X) (hx : c.region s x) :
    HasSmallDyadicCycle (adj x) b := by
  classical
  generalize hn : c.rank s = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases inj : Function.Injective (c.vertex s x)
    · exact ⟨c.power s, c.minPower s, c.maxLength s, c.vertex s x, inj, c.closes s x hx⟩
    · have dup : ∃ i j, i ≠ j ∧ c.vertex s x i = c.vertex s x j := by
        by_contra h
        apply inj
        intro i j e
        by_contra ne
        exact h ⟨i, j, ne, e⟩
      obtain ⟨i, j, ne, e⟩ := dup
      obtain ⟨t, ht, hx'⟩ := c.collision s x hx i j ne e
      exact ih (c.rank t) (hn ▸ ht) t hx' rfl

/-- A family of roots extends soundness from regions to all assignments. -/
theorem Certificate.sound_of_cover {X V I : Type*} {adj : X → V → V → Prop} {b : Nat}
    (c : Certificate (I := I) adj b) (root : ∀ x, ∃ s, c.region s x) :
    ∀ x, HasSmallDyadicCycle (adj x) b := by
  intro x
  obtain ⟨s, h⟩ := root x
  exact c.sound s x h

#print axioms Certificate.sound
#print axioms Certificate.sound_of_cover
end EGCollision
