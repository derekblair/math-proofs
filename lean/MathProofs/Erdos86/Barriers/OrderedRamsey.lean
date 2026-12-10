import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ramsey's theorem for ordered pairs, with the greedy bound

PROOF.md §"Quantitative and approximate versions" uses the elementary greedy multicolour Ramsey
bound. Colour each pair `k < l` of a finite linearly ordered set `X` by `χ k l`, with `c`
colours.

* Greedy chains (`exists_greedy`): if `(c + 1)^T ≤ |X|`, then `X` contains `T` elements and a
  colouring `κ` of them with `χ k l = κ k` whenever `k < l`. Take the least element, keep the
  largest colour class of its pairs, and repeat.
* Homogeneous sets (`exists_homogeneous`): if `(c + 1)^{c M + 1} ≤ |X|`, more than `M` elements of
  `X` have all their pairs of one colour, by pigeonhole on `κ`.
-/

namespace MathProofs.Erdos86.Barriers

open Finset

namespace OrderedRamsey

variable {α κ : Type*} [LinearOrder α] [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- **Greedy chains.** If `(c + 1)^T ≤ |X|` for `c` colours, then `X` contains `T` elements and a
colouring `κ` of them with `χ k l = κ k` whenever `k < l`. -/
theorem exists_greedy (χ : α → α → κ) :
    ∀ (T : ℕ) (X : Finset α), (Fintype.card κ + 1) ^ T ≤ X.card →
      ∃ Y ⊆ X, Y.card = T ∧ ∃ col : α → κ, ∀ k ∈ Y, ∀ l ∈ Y, k < l → χ k l = col k := by
  intro T
  induction T with
  | zero =>
    intro X _
    exact ⟨∅, empty_subset _, card_empty, fun _ => Classical.arbitrary κ,
      fun k hk => absurd hk (notMem_empty k)⟩
  | succ T ih =>
    intro X hX
    have hne : X.Nonempty := by
      rw [← card_pos]
      exact lt_of_lt_of_le (by positivity) hX
    obtain ⟨x, hxX, hxmin⟩ : ∃ x ∈ X, ∀ k ∈ X, x ≤ k :=
      ⟨X.min' hne, min'_mem X hne, fun k hk => min'_le X k hk⟩
    have hX'card : (X.erase x).card + 1 = X.card := card_erase_add_one hxX
    have hpow : 1 ≤ (Fintype.card κ + 1) ^ T := Nat.one_le_pow _ _ (by omega)
    have hbig : (univ : Finset κ).card * (Fintype.card κ + 1) ^ T ≤ (X.erase x).card := by
      rw [card_univ]
      have h := hX
      rw [pow_succ] at h
      nlinarith
    obtain ⟨c0, -, hc0⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := X.erase x)
      (t := (univ : Finset κ)) (f := χ x) (fun _ _ => mem_univ _) univ_nonempty hbig
    obtain ⟨Y, hYX, hYcard, col, hcol⟩ := ih _ hc0
    have hxY : x ∉ Y := fun h => by
      have := (mem_filter.1 (hYX h)).1
      exact notMem_erase x X this
    have hgt : ∀ k ∈ Y, x < k := fun k hk => by
      have hk' := (mem_filter.1 (hYX hk)).1
      exact lt_of_le_of_ne (hxmin k (mem_of_mem_erase hk')) (Ne.symm (ne_of_mem_erase hk'))
    refine ⟨insert x Y, insert_subset hxX
      (fun k hk => mem_of_mem_erase (mem_filter.1 (hYX hk)).1),
      by rw [card_insert_of_notMem hxY, hYcard], Function.update col x c0, ?_⟩
    intro k hk l hl hkl
    rw [mem_insert] at hk hl
    rcases hk with rfl | hk
    · rcases hl with rfl | hl
      · exact absurd hkl (lt_irrefl _)
      · rw [Function.update_self]
        exact (mem_filter.1 (hYX hl)).2
    · have hkx : k ≠ x := (hgt k hk).ne'
      rcases hl with rfl | hl
      · exact absurd (hkl.trans (hgt k hk)) (lt_irrefl _)
      · rw [Function.update_of_ne hkx]
        exact hcol k hk l hl hkl

/-- **Homogeneous sets.** If `(c + 1)^{c M + 1} ≤ |X|` for `c` colours, then more than `M`
elements of `X` have all their pairs `k < l` of one colour. -/
theorem exists_homogeneous (χ : α → α → κ) (M : ℕ) (X : Finset α)
    (hX : (Fintype.card κ + 1) ^ (Fintype.card κ * M + 1) ≤ X.card) :
    ∃ I ⊆ X, M < I.card ∧ ∃ c0 : κ, ∀ k ∈ I, ∀ l ∈ I, k < l → χ k l = c0 := by
  obtain ⟨Y, hYX, hYcard, col, hcol⟩ := exists_greedy χ _ X hX
  obtain ⟨c0, -, hc0⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Y)
    (t := (univ : Finset κ)) (f := col) (n := M) (fun _ _ => mem_univ _)
    (by rw [card_univ, hYcard]; omega)
  refine ⟨Y.filter (col · = c0), (filter_subset _ _).trans hYX, hc0, c0, fun k hk l hl hkl => ?_⟩
  rw [mem_filter] at hk hl
  rw [hcol k hk.1 l hl.1 hkl, hk.2]

end OrderedRamsey

end MathProofs.Erdos86.Barriers
