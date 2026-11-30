import PosetSeparatorSwap

namespace IntervalEndpointSeparator

open PosetSeparatorSwap

variable {P : Type*} [PartialOrder P]

/-- An interval realization. Neither canonicity nor height is needed for
the local endpoint test. -/
structure Representation (P : Type*) [LT P] where
  left : P → ℕ
  right : P → ℕ
  valid : ∀ x, left x ≤ right x
  lt_iff : ∀ {x y}, x < y ↔ right x < left y

variable (R : Representation P)

/-- Consecutive right endpoints at a common left endpoint, with a unique
interval starting at the larger right endpoint, give an upper separator.
In particular the common left endpoint may be 1. -/
theorem upper_of_endpoint {x y w : P} (hleft : R.left x = R.left y)
    (hgap : R.right x + 1 = R.right y)
    (hstart : R.left w = R.right y) (hunique : ∀ z, R.left z = R.right y → z = w) :
    Separator x y w := by
  have hx := R.valid x
  have hy := R.valid y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    subst y
    omega
  · rw [R.lt_iff]
    omega
  · rw [R.lt_iff]
    omega
  · intro u
    simp only [R.lt_iff, hleft]
  · intro v
    simp only [R.lt_iff]
    constructor
    · intro hv
      by_cases h : R.right y < R.left v
      · exact Or.inl h
      · exact Or.inr (hunique v (by omega))
    · rintro (h | rfl) <;> omega
  · intro v hv
    have hw := R.valid w
    rw [R.lt_iff] at hv ⊢
    omega

/-- Consecutive left endpoints at a common right endpoint, with a unique
interval ending at the smaller left endpoint, give a separator in the
opposite order; the common right endpoint may be the magnitude. -/
theorem lower_of_endpoint {x y w : P} (hright : R.right x = R.right y)
    (hgap : R.left x + 1 = R.left y)
    (hend : R.right w = R.left x) (hunique : ∀ z, R.right z = R.left x → z = w) :
    Separator (P:=Pᵒᵈ) y x w := by
  have hx := R.valid x
  have hy := R.valid y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' : y = x := h
    subst y
    omega
  · change ¬ x < y
    rw [R.lt_iff]
    omega
  · change ¬ y < x
    rw [R.lt_iff]
    omega
  · intro u
    change y < OrderDual.ofDual u ↔ x < OrderDual.ofDual u
    simp only [R.lt_iff, hright]
  · intro v
    change OrderDual.ofDual v < y ↔ OrderDual.ofDual v < x ∨ OrderDual.ofDual v = w
    simp only [R.lt_iff]
    constructor
    · intro hv
      by_cases h : R.right (OrderDual.ofDual v) < R.left x
      · exact Or.inl h
      · exact Or.inr (hunique (OrderDual.ofDual v) (by omega))
    · rintro (h | hz)
      · omega
      · rw [hz]; omega
  · intro v hv
    change OrderDual.ofDual v < w at hv
    change OrderDual.ofDual v < x
    have hw := R.valid w
    rw [R.lt_iff] at hv ⊢
    omega

section Count

variable [Fintype P] [DecidableEq P]

/-- Reverse all positions to reverse the poset and each linear order. -/
def reverseRank (e : Ranking P) : Ranking Pᵒᵈ where
  rank := e.rank.trans Fin.revPerm
  respects {a b} hab := Fin.rev_lt_rev.mpr (e.respects (show OrderDual.ofDual b < OrderDual.ofDual a from hab))

/-- The reverse map is given explicitly to avoid nondefinitional
identifications of order-dual aliases downstream. -/
def unreversedRank (e : Ranking Pᵒᵈ) : Ranking P where
  rank := e.rank.trans Fin.revPerm
  respects {a b} hab := Fin.rev_lt_rev.mpr (e.respects (show OrderDual.toDual b < OrderDual.toDual a from hab))

def rankDualEquiv : Ranking P ≃ Ranking Pᵒᵈ where
  toFun := reverseRank
  invFun := unreversedRank
  left_inv e := by
    apply Ranking.ext_rank
    intro a
    exact Fin.rev_rev (e.rank a)
  right_inv e := by
    apply Ranking.ext_rank
    intro a
    exact Fin.rev_rev (e.rank a)

/-- The event "y precedes x" becomes "x precedes y" in the dual. -/
def earlyDualEquiv (x y : P) :
    {e : Ranking P // e.rank y < e.rank x} ≃
      {e : Ranking Pᵒᵈ // e.rank x < e.rank y} where
  toFun e := ⟨reverseRank e.1, Fin.rev_lt_rev.mpr e.2⟩
  invFun e := ⟨unreversedRank e.1, Fin.rev_lt_rev.mpr e.2⟩
  left_inv e := Subtype.ext (rankDualEquiv.left_inv e.1)
  right_inv e := Subtype.ext (rankDualEquiv.right_inv e.1)

/-- Exact uniform probability, computed as a ratio of finite rank sets. -/
noncomputable def beforeProbability (a b : P) : ℚ :=
  (Nat.card {e : Ranking P // e.rank a < e.rank b} : ℚ) / Nat.card (Ranking P)

omit [DecidableEq P] in
theorem beforeProbability_dual (x y : P) :
    beforeProbability (P:=P) y x = beforeProbability (P:=Pᵒᵈ) x y := by
  unfold beforeProbability
  rw [Nat.card_congr (earlyDualEquiv x y), Nat.card_congr (rankDualEquiv (P:=P))]

/-- A local endpoint witness at a shared left endpoint proves balance in
the original order, without any assumption on other intervals. -/
theorem upper_probability {x y w : P} (hleft : R.left x = R.left y)
    (hgap : R.right x + 1 = R.right y)
    (hstart : R.left w = R.right y) (hunique : ∀ z, R.left z = R.right y → z = w) :
    (1/3 : ℚ) ≤ beforeProbability y x ∧ beforeProbability y x ≤ 1/2 :=
  (upper_of_endpoint R hleft hgap hstart hunique).probability_bounds

/-- A local endpoint witness at a shared right endpoint proves balance
for the original order, by actual reversal of the extension sets. -/
theorem lower_probability {x y w : P} (hright : R.right x = R.right y)
    (hgap : R.left x + 1 = R.left y)
    (hend : R.right w = R.left x) (hunique : ∀ z, R.right z = R.left x → z = w) :
    (1/3 : ℚ) ≤ beforeProbability y x ∧ beforeProbability y x ≤ 1/2 := by
  rw [beforeProbability_dual]
  exact (lower_of_endpoint R hright hgap hend hunique).probability_bounds

end Count

#print axioms upper_of_endpoint
#print axioms lower_of_endpoint
#print axioms rankDualEquiv
#print axioms earlyDualEquiv
#print axioms upper_probability
#print axioms lower_probability
end IntervalEndpointSeparator
