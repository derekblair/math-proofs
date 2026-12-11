import MathProofs.FranklHeightSix.Band.Incomparable.BothAtomic
import MathProofs.FranklHeightSix.Band.NestedSmall
import MathProofs.FranklHeightSix.LastBands

/-!
# Bounded residual configurations for the last two size bands

Combining all analytic exclusions of `Band/NestedGap.lean`, `Band/Incomparable.lean`,
`Band/NestedSmall.lean`, `Band/Incomparable/Attached.lean`, and `Band/Incomparable/BothAtomic.lean`,
every `TwoZero` pair in bands `k = 3, 4` (`n ≥ 13`, with at most two triples through each point)
satisfies `BoundedCrossFree`:

* it satisfies `SmallCrossFree` (nested gap at most four, not two three-point complements);
* if nested, the smaller complement is atomic (eliminating audit gap G1) and `n < 512`;
* if incomparable, at least one complement is atomic, any attached complement has size at most
  four paired with an atomic complement of size at least four and `n < 64`, and in all cases
  `n < 1024`.

In particular, no `TwoZero` pair — and hence no critical pair of the fifth or sixth band — exists
for `n ≥ 1024` (`TwoZero.card_lt_1024`, `CriticalPair.card_lt_1024`).
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-- The remaining bounded two-extra configurations after all analytic exclusions:
* nested pairs have gap at most four, an atomic smaller complement, and `n < 512`;
* incomparable pairs are not both of size three, have at least one atomic complement, have
  `n < 64` with attached size `≤ 4` and atomic size `≥ 4` whenever one is attached, and satisfy
  `n < 1024`. -/
def BoundedCrossFree (F : Finset (Finset α)) (E E' : Finset α) : Prop :=
  SmallCrossFree F E E' ∧
    (E' ⊆ E → AtomicBlock F E ∧ (ground F).card < 512) ∧
    (E ⊆ E' → AtomicBlock F E' ∧ (ground F).card < 512) ∧
    (¬ E' ⊆ E ∧ ¬ E ⊆ E' →
      (AtomicBlock F E ∨ AtomicBlock F E') ∧
      (¬ AtomicBlock F E → (ground F \ E).card ≤ 4 ∧ 4 ≤ (ground F \ E').card ∧
        (ground F).card < 64) ∧
      (¬ AtomicBlock F E' → (ground F \ E').card ≤ 4 ∧ 4 ≤ (ground F \ E).card ∧
        (ground F).card < 64) ∧
      (ground F).card < 1024)

/-- Every bounded residual configuration has universe size strictly below `1024`. -/
theorem BoundedCrossFree.card_lt_1024 {E E' : Finset α} (hb : BoundedCrossFree F E E') :
    (ground F).card < 1024 := by
  by_cases h1 : E' ⊆ E
  · have := (hb.2.1 h1).2; omega
  by_cases h2 : E ⊆ E'
  · have := (hb.2.2.1 h2).2; omega
  exact (hb.2.2.2 ⟨h1, h2⟩).2.2.2

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- Every `TwoZero` pair in bands `k = 3, 4` (`n ≥ 13`, sparse triples) satisfies the bounded
residual predicate `BoundedCrossFree`. -/
theorem boundedCrossFree (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    BoundedCrossFree F E E' := by
  refine ⟨ht.smallCrossFree hF hk3 hk4 h13 htri,
    fun hE'E => ht.nested_bounded hF hk3 hk4 h13 htri hE'E,
    fun hEE' => ht.swap.nested_bounded hF hk3 hk4 h13 htri hEE',
    fun hinc => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlarge, hlarge'⟩ := ht.realized_both hF hk3 hk4 h13
  have hat_or : AtomicBlock F E ∨ AtomicBlock F E' := by
    by_contra hno
    push Not at hno
    exact ht.incomparable_both_attached_absurd hF hk3 hk4 h13 htri hinc hno.1 hno.2
  have hattE : ¬ AtomicBlock F E →
      (ground F \ E).card ≤ 4 ∧ 4 ≤ (ground F \ E').card ∧ (ground F).card < 64 := fun hatt => by
    have hat' : AtomicBlock F E' := hat_or.resolve_left hatt
    refine ⟨?_, ?_, ?_⟩
    · by_contra h5
      exact ht.incomparable_attached_five_absurd hF hk3 hk4 h13 hinc hatt (by omega)
    · by_contra hlt
      exact ht.incomparable_attached_three_absurd hF hk3 hk4 h13 htri hinc hatt (by omega)
    · by_contra h64
      exact ht.incomparable_one_attached_large_absurd hF hk3 hk4 (by omega) htri hinc hatt hat'
  have hattE' : ¬ AtomicBlock F E' →
      (ground F \ E').card ≤ 4 ∧ 4 ≤ (ground F \ E).card ∧ (ground F).card < 64 := fun hatt' => by
    have hat : AtomicBlock F E := hat_or.resolve_right hatt'
    refine ⟨?_, ?_, ?_⟩
    · by_contra h5
      exact ht.swap.incomparable_attached_five_absurd hF hk3 hk4 h13 ⟨hinc.2, hinc.1⟩ hatt'
        (by omega)
    · by_contra hlt
      exact ht.swap.incomparable_attached_three_absurd hF hk3 hk4 h13 htri ⟨hinc.2, hinc.1⟩ hatt'
        (by omega)
    · by_contra h64
      exact ht.swap.incomparable_one_attached_large_absurd hF hk3 hk4 (by omega) htri
        ⟨hinc.2, hinc.1⟩ hatt' hat
  have h1024 : (ground F).card < 1024 := by
    by_cases hA : AtomicBlock F E
    · by_cases hA' : AtomicBlock F E'
      · by_contra hge
        exact ht.incomparable_both_atomic_large_absurd hF hk3 hk4 (by omega) htri hinc hA hA'
      · have := (hattE' hA').2.2; omega
    · have := (hattE hA).2.2; omega
  exact ⟨hat_or, hattE, hattE', h1024⟩

/-- No `TwoZero` pair exists in bands `k = 3, 4` on `n ≥ 1024` points (given sparse triples). -/
theorem card_lt_1024 (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    (ground F).card < 1024 :=
  (ht.boundedCrossFree hF hk3 hk4 h13 htri).card_lt_1024

end TwoZero

/-- No critical pair exists in bands `k = 3, 4` on `n ≥ 1024` points (given sparse triples). -/
theorem CriticalPair.card_lt_1024 {x y : α} {k : ℕ} (hc : CriticalPair F x y k)
    (hF : IsMinimum 6 F) (hk3 : 3 ≤ k) (hk4 : k ≤ 4)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2)
    (h13 : 13 ≤ (ground F).card) : (ground F).card < 1024 := by
  obtain ⟨E, E', ht⟩ := hc.exists_twoZero hF hk3 hk4 h13 htri
  exact ht.card_lt_1024 hF hk3 hk4 h13 htri

end FranklHeightSix
