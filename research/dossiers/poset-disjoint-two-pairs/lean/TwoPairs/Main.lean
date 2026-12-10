import TwoPairs.Bridge
import TwoPairs.Universe
import Mathlib.Order.Preorder.Chain

/-!
# Theorem 1.1: a chain plus an induced `2+2` has a balanced pair

Let `P` be a finite poset whose ground set is the disjoint union of a chain `A` (possibly empty)
and `Q = {b₁, b₂, c₁, c₂}` with `b₁ < b₂`, `c₁ < c₂` and every `bᵢ` incomparable with every `cⱼ`.
Then `P` has a balanced pair: incomparable `x`, `y` with `1/3 ≤ Pr[x ≺ y] ≤ 2/3`, where `Pr` is
over a uniformly random linear extension (`probLT`, `TwoPairs.LinExt`).

Proof: the profile of `P` satisfies `ProfileOK` (Lemma 2.1), so the gap model has a balanced
pair (`hasBal_of_profileOK`: cutoff, normalization, kernel-checked census); the gap encoding
(Lemma 2.2) turns it into a balanced pair of `P`.
-/

namespace TwoPairs

open Finset

/-- Theorem 1.1 for `Q = ![b₁, b₂, c₁, c₂]` packaged as `Config Q`. -/
theorem exists_balanced_of_config {α : Type*} [Fintype α] [DecidableEq α] [PartialOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {Q : Fin 4 → α} (hC : Config Q) :
    ∃ x y : α, 1 / 3 ≤ probLT x y ∧ probLT x y ≤ 2 / 3 := by
  have hP := profileOK_of_config hC
  have he := card_linExt hC
  have hpos := ext_pos hP
  rcases hasBal_of_profileOK hP with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨q, j, hj1, hj2, h1, h2⟩
  · exact ⟨Q 0, Q 2, probLT_balanced (card_event hC (fun f => f (Q 0) < f (Q 2))
      (fun x => x.1 = 0) fun f hf => (event_cross hC hf).1) he hpos h1 h2⟩
  · exact ⟨Q 0, Q 3, probLT_balanced (card_event hC (fun f => f (Q 0) < f (Q 3))
      (fun x => x.1 ≤ 1) fun f hf => (event_cross hC hf).2.1) he hpos h1 h2⟩
  · exact ⟨Q 1, Q 2, probLT_balanced (card_event hC (fun f => f (Q 1) < f (Q 2))
      (fun x => x.2.1 = 0) fun f hf => (event_cross hC hf).2.2.1) he hpos h1 h2⟩
  · exact ⟨Q 1, Q 3, probLT_balanced (card_event hC (fun f => f (Q 1) < f (Q 3))
      (fun x => x.2.1 ≤ 1) fun f hf => (event_cross hC hf).2.2.2) he hpos h1 h2⟩
  · -- the chain pair `{q, a_j}`, with `a_j` the chain element of rank `j < u q ≤ |A|`
    obtain ⟨a, ha, rfl⟩ := exists_lo_eq hC (lt_of_lt_of_le hj2 (Nat.sub_le _ _))
    exact ⟨Q q, a, probLT_balanced (card_event hC (fun f => f (Q q) < f a)
      (fun x => x.2.2 q ≤ lo Q a) fun f hf => event_chain hC hf ha q) he hpos h1 h2⟩

/-- The hypotheses of Theorem 1.1 give `Config ![b₁, b₂, c₁, c₂]`. -/
theorem config_of {α : Type*} [PartialOrder α] {b₁ b₂ c₁ c₂ : α} (hb : b₁ < b₂) (hc : c₁ < c₂)
    (hbc : ∀ b ∈ ({b₁, b₂} : Set α), ∀ c ∈ ({c₁, c₂} : Set α), ¬ b ≤ c ∧ ¬ c ≤ b)
    (hA : IsChain (· ≤ ·) ({b₁, b₂, c₁, c₂}ᶜ : Set α)) : Config ![b₁, b₂, c₁, c₂] := by
  refine ⟨hb, hc, fun i j hi hj => ?_, fun x y hx hy => ?_⟩
  · fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd hi (by decide)
      | exact absurd hj (by decide)
      | exact hbc b₁ (by simp) c₁ (by simp)
      | exact hbc b₁ (by simp) c₂ (by simp)
      | exact hbc b₂ (by simp) c₁ (by simp)
      | exact hbc b₂ (by simp) c₂ (by simp)
  · by_cases hxy : x = y
    · exact Or.inl hxy.le
    · have mem : ∀ z, (∀ i, z ≠ ![b₁, b₂, c₁, c₂] i) → z ∈ ({b₁, b₂, c₁, c₂}ᶜ : Set α) := by
        intro z hz
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hz 0, hz 1, hz 2, hz 3⟩
      exact hA (mem x hx) (mem y hy) hxy

/-- **Theorem 1.1.** Let `α` be a finite poset whose elements other than `b₁, b₂, c₁, c₂` form a
chain, where `b₁ < b₂`, `c₁ < c₂`, and each `bᵢ` is incomparable with each `cⱼ`.  Then `α` has a
balanced pair: incomparable elements `x`, `y` with `1/3 ≤ Pr[x ≺ y] ≤ 2/3` for a uniformly
random linear extension. -/
theorem exists_balanced_pair {α : Type*} [Fintype α] [PartialOrder α] (b₁ b₂ c₁ c₂ : α)
    (hb : b₁ < b₂) (hc : c₁ < c₂)
    (hbc : ∀ b ∈ ({b₁, b₂} : Set α), ∀ c ∈ ({c₁, c₂} : Set α), ¬ b ≤ c ∧ ¬ c ≤ b)
    (hA : IsChain (· ≤ ·) ({b₁, b₂, c₁, c₂}ᶜ : Set α)) :
    ∃ x y : α, (¬ x ≤ y ∧ ¬ y ≤ x) ∧ 1 / 3 ≤ probLT x y ∧ probLT x y ≤ 2 / 3 := by
  classical
  obtain ⟨x, y, h1, h2⟩ := exists_balanced_of_config (config_of hb hc hbc hA)
  exact ⟨x, y, incomp_of_balanced h1 h2, h1, h2⟩

end TwoPairs
