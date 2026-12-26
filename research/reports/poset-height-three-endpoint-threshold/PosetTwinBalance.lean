import IntervalEndpointSeparator

namespace PosetTwinBalance

open PosetSeparatorSwap IntervalEndpointSeparator

variable {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]

private abbrev Early (x y : P) := {e : Ranking P // e.rank x < e.rank y}

private def flipEarly {x y : P} (hn : x ≠ y) (hxy : ¬ x < y) (hyx : ¬ y < x)
    (above : ∀ v, x < v ↔ y < v)
    (below : ∀ u, u < x ↔ u < y)
    (e : Early x y) : Early y x := by
  let f := swapForward e.1 x y hn hxy hyx e.2
    (fun {v} hv => e.1.respects ((above v).1 hv))
    (fun {u} hu => e.1.respects ((below u).2 hu))
  refine ⟨f, ?_⟩
  simpa [f] using e.2

private theorem flipEarly_rank {x y : P} (hn : x ≠ y) (hxy : ¬ x < y)
    (hyx : ¬ y < x) (above : ∀ v, x < v ↔ y < v)
    (below : ∀ u, u < x ↔ u < y) (e : Early x y) (u : P) :
    (flipEarly hn hxy hyx above below e).1.rank u = e.1.rank (Equiv.swap x y u) := rfl

private def flipEquiv {x y : P} (hn : x ≠ y) (hxy : ¬ x < y) (hyx : ¬ y < x)
    (above : ∀ v, x < v ↔ y < v)
    (below : ∀ u, u < x ↔ u < y) : Early x y ≃ Early y x where
  toFun := flipEarly hn hxy hyx above below
  invFun := flipEarly hn.symm hyx hxy (fun v => (above v).symm) (fun u => (below u).symm)
  left_inv := by
    intro e
    apply Subtype.ext
    apply Ranking.ext_rank
    intro a
    simp only [flipEarly_rank]
    rw [Equiv.swap_comm y x, Equiv.swap_apply_self]
  right_inv := by
    intro e
    apply Subtype.ext
    apply Ranking.ext_rank
    intro a
    simp only [flipEarly_rank]
    rw [Equiv.swap_comm y x, Equiv.swap_apply_self]

private def rankingPartition {x y : P} (hn : x ≠ y) : Ranking P ≃ Early x y ⊕ Early y x where
  toFun e := if h : e.rank x < e.rank y then Sum.inl ⟨e,h⟩
    else Sum.inr ⟨e,lt_of_le_of_ne (le_of_not_gt h) (fun h => hn (e.rank.injective h.symm))⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv := by intro e; dsimp only; split <;> rfl
  right_inv := by
    intro e
    cases e with
    | inl e => simp [e.2]
    | inr e => simp [not_lt_of_gt e.2]

theorem twins_probability_half {x y : P} (hn : x ≠ y) (hxy : ¬ x < y) (hyx : ¬ y < x)
    (above : ∀ v, x < v ↔ y < v) (below : ∀ u, u < x ↔ u < y) :
    beforeProbability x y = (1/2 : ℚ) := by
  have hc := Nat.card_congr (flipEquiv hn hxy hyx above below)
  have ht := Nat.card_congr (rankingPartition hn)
  rw [Nat.card_sum, ←hc] at ht
  have := Separator.ranking_nonempty (P:=P)
  have hp : (0 : ℚ) < Nat.card (Ranking P) := by exact_mod_cast Nat.card_pos
  have he : (Nat.card (Ranking P) : ℚ) = 2 * (Nat.card (Early x y) : ℚ) := by
    exact_mod_cast (show Nat.card (Ranking P) = 2 * Nat.card (Early x y) by omega)
  unfold beforeProbability
  exact (div_eq_iff (ne_of_gt hp)).2 (by change (Nat.card (Early x y) : ℚ) = _; linarith)

theorem coordinate_twins {x y : P} (R : Representation P) (hn : x ≠ y)
    (hl : R.left x = R.left y) (hr : R.right x = R.right y) :
    beforeProbability x y = (1/2 : ℚ) := by
  apply twins_probability_half hn (fun h => ?_) (fun h => ?_)
  · intro v
    simp only [R.lt_iff, hr]
  · intro u
    simp only [R.lt_iff, hl]
  · have hh := R.lt_iff.1 h
    have hx := R.valid x
    omega
  · have hh := R.lt_iff.1 h
    have hy := R.valid y
    omega

#print axioms twins_probability_half
#print axioms coordinate_twins
end PosetTwinBalance
