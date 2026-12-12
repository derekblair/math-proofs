import MathProofs.FranklHeightSix.Band.Incomparable.OneAttached
import MathProofs.FranklHeightSix.Band.NestedSmall.Complete
import MathProofs.FranklHeightSix.LastBands

/-!
# Bounded residual configurations for the last two size bands

Combining all analytic exclusions of `Band/NestedGap.lean`, `Band/Incomparable.lean`,
`Band/NestedSmall.lean`, `Band/NestedSmall/Complete.lean`, `Band/Incomparable/Attached.lean`,
`Band/Incomparable/OneAttached.lean`, and `Band/Incomparable/BothAtomic.lean`, every `TwoZero`
pair in bands `k = 3, 4` (`n ≥ 13`, with at most two triples through each point) satisfies
`BoundedCrossFree`:

* no nested pair exists at all (`TwoZero.nested_absurd`: an attached smaller complement is
  impossible and an atomic one is impossible, discharging audit gap G1);
* an incomparable pair has two atomic complements (`TwoZero.incomparable_both_attached_absurd`,
  `TwoZero.incomparable_one_attached_absurd`) and `n < 1024`
  (`TwoZero.incomparable_both_atomic_large_absurd`).

In particular, no `TwoZero` pair — and hence no critical pair of the fifth or sixth band — exists
for `n ≥ 1024` (`TwoZero.card_lt_1024`, `CriticalPair.card_lt_1024`).
-/

namespace FranklHeightSix

open Finset

open scoped PairCells

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}

/-- The remaining bounded two-extra configurations after all analytic exclusions: an incomparable
pair with two atomic complements on `n < 1024` points. Nested pairs and incomparable pairs with
an attached complement are impossible for every `n ≥ 13`. -/
def BoundedCrossFree (F : Finset (Finset α)) (E E' : Finset α) : Prop :=
  SmallCrossFree F E E' ∧ ¬ E' ⊆ E ∧ ¬ E ⊆ E' ∧ AtomicBlock F E ∧ AtomicBlock F E' ∧
    (ground F).card < 1024

/-- Every bounded residual configuration has universe size strictly below `1024`. -/
theorem BoundedCrossFree.card_lt_1024 {E E' : Finset α} (hb : BoundedCrossFree F E E') :
    (ground F).card < 1024 :=
  hb.2.2.2.2.2

namespace TwoZero

variable {x y : α} {E E' : Finset α} {k : ℕ}

/-- Every `TwoZero` pair in bands `k = 3, 4` (`n ≥ 13`, sparse triples) satisfies the bounded
residual predicate `BoundedCrossFree`: it is incomparable with two atomic complements. -/
theorem boundedCrossFree (ht : TwoZero F x y E E' k) (hF : IsMinimum 6 F)
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (h13 : 13 ≤ (ground F).card)
    (htri : ∀ a, (F.filter (fun A => A.card = 3 ∧ a ∈ A)).card ≤ 2) :
    BoundedCrossFree F E E' := by
  have hinc : ¬ E' ⊆ E ∧ ¬ E ⊆ E' :=
    ⟨fun h => ht.nested_absurd hF hk3 hk4 h13 htri (Or.inl h),
      fun h => ht.nested_absurd hF hk3 hk4 h13 htri (Or.inr h)⟩
  have hat_or : AtomicBlock F E ∨ AtomicBlock F E' := by
    by_contra hno
    push Not at hno
    exact ht.incomparable_both_attached_absurd hF hk3 hk4 h13 htri hinc hno.1 hno.2
  have hattE : AtomicBlock F E := by
    by_contra hatt
    exact ht.incomparable_one_attached_absurd hF hk3 hk4 h13 htri hinc hatt
      (hat_or.resolve_left hatt)
  have hattE' : AtomicBlock F E' := by
    by_contra hatt'
    exact ht.swap.incomparable_one_attached_absurd hF hk3 hk4 h13 htri ⟨hinc.2, hinc.1⟩ hatt'
      hattE
  have h1024 : (ground F).card < 1024 := by
    by_contra hge
    exact ht.incomparable_both_atomic_large_absurd hF hk3 hk4 (by omega) htri hinc hattE hattE'
  exact ⟨ht.smallCrossFree hF hk3 hk4 h13 htri, hinc.1, hinc.2, hattE, hattE', h1024⟩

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
