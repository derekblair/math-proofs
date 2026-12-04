import Mathlib

namespace BalancedNine.PairBudget

open scoped BigOperators

variable {Pair Direction : Type*} [DecidableEq Direction]

/-- The number of correction pairs charged to one direction. Each pair has
one direction because dir is a function, not a relation. -/
def spent (pairs : Finset Pair) (dir : Pair → Direction) (d : Direction) : ℕ :=
  (pairs.filter fun p => dir p = d).card

theorem sum_spent_le (pairs : Finset Pair) (dir : Pair → Direction)
    (ds : Finset Direction) :
    (∑ d ∈ ds, spent pairs dir d) ≤ pairs.card := by
  unfold spent
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_filter_le _ _

/-- Each forbidden direction spends at least a; each candidate direction
except the unpaired ones spends at least one. Charge against one global budget. -/
theorem weighted_floor (pairs : Finset Pair) (dir : Pair → Direction)
    (forbidden candidates : Finset Direction) (a floor budget : ℕ)
    (hd : Disjoint forbidden candidates)
    (hcost : ∀ d ∈ forbidden, a ≤ spent pairs dir d)
    (hfloor : floor ≤ a * forbidden.card + candidates.card)
    (hbudget : pairs.card ≤ budget) :
    floor - budget ≤ (candidates.filter fun d => spent pairs dir d = 0).card := by
  let zero := candidates.filter fun d => spent pairs dir d = 0
  let nonzero := candidates \ zero
  have hz : zero ⊆ candidates := Finset.filter_subset _ _
  have hc : nonzero.card + zero.card = candidates.card :=
    Finset.card_sdiff_add_card_eq_card hz
  have hdis : Disjoint forbidden nonzero := by
    apply Finset.disjoint_left.mpr
    intro d hf hn
    exact Finset.disjoint_left.mp hd hf (Finset.mem_sdiff.mp hn).1
  have hsum :
      (∑ d ∈ forbidden, spent pairs dir d) + (∑ d ∈ nonzero, spent pairs dir d) ≤
        pairs.card := by
    rw [← Finset.sum_union hdis]
    exact sum_spent_le pairs dir _
  have hleft : a * forbidden.card ≤ ∑ d ∈ forbidden, spent pairs dir d := by
    rw [Nat.mul_comm, ← Finset.sum_const_nat (f := fun _ : Direction => a)
      (fun _ _ => rfl)]
    exact Finset.sum_le_sum hcost
  have hright : nonzero.card ≤ ∑ d ∈ nonzero, spent pairs dir d := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro d hd'
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hd'
    have hp : spent pairs dir d ≠ 0 := by
      intro h
      apply hn
      exact Finset.mem_filter.mpr ⟨hm, h⟩
    omega
  calc
    floor - budget ≤ zero.card := by omega
    _ = _ := rfl

theorem nineFlipCharge (pairs : Finset Pair) (dir : Pair → Direction)
    (small twelve : Finset Direction) (hd : Disjoint small twelve)
    (hcost : ∀ d ∈ small, 2 ≤ spent pairs dir d)
    (hfloor : 50 ≤ 2 * small.card + twelve.card)
    (hbudget : pairs.card ≤ 36) :
    14 ≤ (twelve.filter fun d => spent pairs dir d = 0).card :=
  weighted_floor pairs dir small twelve 2 50 36 hd hcost hfloor hbudget

#print axioms sum_spent_le
#print axioms weighted_floor
#print axioms nineFlipCharge

end BalancedNine.PairBudget

