import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Linear extensions of a finite poset

A linear extension of a finite poset `α` is a strictly monotone bijection `α → Fin |α|`
(`LinExt α`), and `probLT x y` is the probability that `x` precedes `y` in a uniformly random
linear extension.  This file is independent of the chain-plus-`2+2` setting.

* `ofKey k` ranks `α` by an injective key `k : α → ℕ`; it is a linear extension when `k` is
  strictly monotone (`ofKey_mem`), and every linear extension is the ranking by any key that
  induces the same order (`eq_ofKey`).
* A balanced pair is automatically an incomparable pair (`incomp_of_balanced`).
-/

namespace TwoPairs

open Finset

variable {α : Type*} [Fintype α]

/-- The linear extensions of a finite poset: strictly monotone bijections `α → Fin |α|`. -/
def LinExt (α : Type*) [Fintype α] [Preorder α] : Set (α → Fin (Fintype.card α)) :=
  {f | Function.Bijective f ∧ StrictMono f}

/-- `Pr[x ≺ y]`: the probability that `x` precedes `y` in a uniformly random linear extension. -/
noncomputable def probLT [Preorder α] (x y : α) : ℚ :=
  (Nat.card {f // f ∈ LinExt α ∧ f x < f y} : ℚ) / (Nat.card (LinExt α) : ℚ)

theorem mem_linExt [Preorder α] {f : α → Fin (Fintype.card α)} :
    f ∈ LinExt α ↔ Function.Bijective f ∧ StrictMono f := Iff.rfl

/-! ### Ranking by a key -/

/-- The number of elements with a smaller key. -/
def rankBy (k : α → ℕ) (y : α) : ℕ := #(univ.filter fun z => k z < k y)

theorem rankBy_lt_card (k : α → ℕ) (y : α) : rankBy k y < Fintype.card α := by
  rw [← card_univ]
  exact card_lt_card (filter_ssubset.2 ⟨y, mem_univ _, lt_irrefl _⟩)

theorem rankBy_lt_rankBy {k : α → ℕ} {y z : α} (h : k z < k y) : rankBy k z < rankBy k y := by
  refine card_lt_card ((ssubset_iff_of_subset fun w hw => ?_).2 ⟨z, ?_, ?_⟩)
  · simp only [mem_filter, mem_univ, true_and] at hw ⊢; omega
  · simp only [mem_filter, mem_univ, true_and]; exact h
  · simp only [mem_filter, mem_univ, true_and]; exact lt_irrefl _

/-- The ranking of `α` by the key `k`, as positions `Fin |α|`. -/
def ofKey (k : α → ℕ) (y : α) : Fin (Fintype.card α) := ⟨rankBy k y, rankBy_lt_card k y⟩

theorem ofKey_lt_iff {k : α → ℕ} (hk : Function.Injective k) {y z : α} :
    ofKey k z < ofKey k y ↔ k z < k y := by
  rw [Fin.lt_def]
  show rankBy k z < rankBy k y ↔ k z < k y
  constructor
  · intro h
    rcases lt_trichotomy (k z) (k y) with h' | h' | h'
    · exact h'
    · rw [hk h'] at h; exact absurd h (lt_irrefl _)
    · exact absurd (rankBy_lt_rankBy h') (Nat.lt_asymm h)
  · exact rankBy_lt_rankBy

theorem ofKey_injective {k : α → ℕ} (hk : Function.Injective k) :
    Function.Injective (ofKey k) := by
  intro y z h
  rcases lt_trichotomy (k y) (k z) with h' | h' | h'
  · exact absurd h ((ofKey_lt_iff hk).2 h').ne
  · exact hk h'
  · exact absurd h ((ofKey_lt_iff hk).2 h').ne'

theorem ofKey_bijective {k : α → ℕ} (hk : Function.Injective k) :
    Function.Bijective (ofKey k) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨ofKey_injective hk, (Fintype.card_fin _).symm⟩

/-- Ranking by an injective, strictly monotone key is a linear extension. -/
theorem ofKey_mem [Preorder α] {k : α → ℕ} (hk : Function.Injective k)
    (hmono : ∀ z y, z < y → k z < k y) : ofKey k ∈ LinExt α :=
  ⟨ofKey_bijective hk, fun z y h => (ofKey_lt_iff hk).2 (hmono z y h)⟩

/-- A position is the number of earlier elements. -/
theorem val_eq_card_lt {f : α → Fin (Fintype.card α)} (hf : Function.Bijective f) (y : α) :
    (f y : ℕ) = #(univ.filter fun z => f z < f y) := by
  have h : (univ.filter fun z => f z < f y).map ⟨f, hf.1⟩ = Iio (f y) := by
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_Iio, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hi; obtain ⟨z, rfl⟩ := hf.2 i; exact ⟨z, hi, rfl⟩
  rw [← card_map ⟨f, hf.1⟩, h, Fin.card_Iio]

/-- A bijection onto positions is the ranking by any key inducing the same order. -/
theorem eq_ofKey {f : α → Fin (Fintype.card α)} (hf : Function.Bijective f) {k : α → ℕ}
    (h : ∀ y z, f z < f y ↔ k z < k y) : f = ofKey k := by
  funext y
  apply Fin.ext
  rw [val_eq_card_lt hf]
  exact congrArg card (filter_congr fun z _ => h y z)

/-! ### Balanced pairs -/

/-- Integer bounds `e ≤ 3n ≤ 2e` on the counts give `1/3 ≤ Pr[x ≺ y] ≤ 2/3`. -/
theorem probLT_balanced [Preorder α] {x y : α} {n e : ℕ}
    (hn : Nat.card {f // f ∈ LinExt α ∧ f x < f y} = n) (he : Nat.card (LinExt α) = e)
    (hpos : 0 < e) (h1 : e ≤ 3 * n) (h2 : 3 * n ≤ 2 * e) :
    1 / 3 ≤ probLT x y ∧ probLT x y ≤ 2 / 3 := by
  have hq : (0 : ℚ) < e := by exact_mod_cast hpos
  have q1 : (e : ℚ) ≤ 3 * n := by exact_mod_cast h1
  have q2 : 3 * (n : ℚ) ≤ 2 * e := by exact_mod_cast h2
  rw [probLT, hn, he]
  constructor
  · rw [le_div_iff₀ hq]; linarith
  · rw [div_le_iff₀ hq]; linarith

/-- A balanced pair is an incomparable pair. -/
theorem incomp_of_balanced [PartialOrder α] {x y : α} (h1 : 1 / 3 ≤ probLT x y)
    (h2 : probLT x y ≤ 2 / 3) : ¬ x ≤ y ∧ ¬ y ≤ x := by
  have zero : (∀ f ∈ LinExt α, ¬ f x < f y) → False := by
    intro hP
    have : Nat.card {f // f ∈ LinExt α ∧ f x < f y} = 0 :=
      Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨f, hf, hxy⟩ => hP f hf hxy⟩)
    rw [probLT, this, Nat.cast_zero, zero_div] at h1
    linarith
  refine ⟨fun hxy => ?_, fun hyx => ?_⟩
  · rcases hxy.lt_or_eq with hlt | rfl
    · -- every linear extension puts `x` before `y`
      have : Nat.card {f // f ∈ LinExt α ∧ f x < f y} = Nat.card (LinExt α) :=
        Nat.card_congr (Equiv.subtypeEquivRight fun f =>
          ⟨fun h => h.1, fun h => ⟨h, (mem_linExt.1 h).2 hlt⟩⟩)
      rw [probLT, this] at h1 h2
      rcases Nat.eq_zero_or_pos (Nat.card (LinExt α)) with h0 | hpos
      · rw [h0, Nat.cast_zero, div_zero] at h1; linarith
      · rw [div_self (by exact_mod_cast hpos.ne')] at h2; linarith
    · exact zero fun f _ h => lt_irrefl _ h
  · rcases hyx.lt_or_eq with hlt | rfl
    · exact zero fun f hf h => lt_asymm h ((mem_linExt.1 hf).2 hlt)
    · exact zero fun f _ h => lt_irrefl _ h

end TwoPairs
