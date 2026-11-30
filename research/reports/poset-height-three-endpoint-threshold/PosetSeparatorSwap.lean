import Mathlib

namespace PosetSeparatorSwap

variable {P : Type*} [Fintype P] [DecidableEq P] [PartialOrder P]

/-- A linear extension as the bijection from a label to its position. -/
structure Ranking (P : Type*) [Fintype P] [PartialOrder P] where
  rank : P ≃ Fin (Fintype.card P)
  respects : ∀ ⦃u v : P⦄, u < v → rank u < rank v

omit [DecidableEq P] in
@[ext] theorem Ranking.ext_rank {e f : Ranking P}
    (h : ∀ a, e.rank a = f.rank a) : e = f := by
  cases e
  cases f
  congr 1
  exact Equiv.ext h

instance : Finite (Ranking P) :=
  Finite.of_injective Ranking.rank (fun _ _ h => Ranking.ext_rank (congrFun (congrArg DFunLike.coe h)))

/-- Swap labels `a,b` when they are incomparable, with `a` currently earlier.
Only two kinds of constraints can be crossed: successors of `a` and
predecessors of `b`. The other incident edges move in the safe direction. -/
def swapForward (e : Ranking P) (a b : P)
    (_hn : a ≠ b) (hab : ¬ a < b) (hba : ¬ b < a)
    (hr : e.rank a < e.rank b)
    (hUp : ∀ ⦃v⦄, a < v → e.rank b < e.rank v)
    (hDown : ∀ ⦃u⦄, u < b → e.rank u < e.rank a) : Ranking P where
  rank := (Equiv.swap a b).trans e.rank
  respects := by
    intro u v huv
    change e.rank (Equiv.swap a b u) < e.rank (Equiv.swap a b v)
    by_cases hua : u = a
    · subst u
      have hva : v ≠ a := ne_of_gt huv
      have hvb : v ≠ b := fun h => hab (h ▸ huv)
      simpa only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb] using hUp huv
    by_cases hub : u = b
    · subst u
      have hva : v ≠ a := fun h => hba (h ▸ huv)
      have hvb : v ≠ b := ne_of_gt huv
      simpa only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb] using
        hr.trans (e.respects huv)
    rw [Equiv.swap_apply_of_ne_of_ne hua hub]
    by_cases hva : v = a
    · subst v
      rw [Equiv.swap_apply_left]
      exact (e.respects huv).trans hr
    by_cases hvb : v = b
    · subst v
      rw [Equiv.swap_apply_right]
      exact hDown huv
    rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
    exact e.respects huv

@[simp] theorem swapForward_rank
    (e : Ranking P) (a b : P) (hn hab hba hr hUp hDown) (v : P) :
    (swapForward e a b hn hab hba hr hUp hDown).rank v =
      e.rank (Equiv.swap a b v) := rfl

/-- Structural hypotheses for the upper singleton-separator test. -/
structure Separator (x y w : P) : Prop where
  xy : x ≠ y
  not_xy : ¬ x < y
  not_yx : ¬ y < x
  lower : ∀ u, u < x ↔ u < y
  upper : ∀ v, x < v ↔ y < v ∨ v = w
  above : ∀ v, w < v → y < v

namespace Separator

variable {x y w : P} (H : Separator x y w)

omit [Fintype P] [DecidableEq P] in
include H in
theorem xw : x < w := (H.upper w).2 (Or.inr rfl)

omit [Fintype P] [DecidableEq P] in
include H in
theorem yw : y ≠ w := by
  intro he
  exact H.not_xy (he ▸ H.xw)

omit [Fintype P] [DecidableEq P] in
include H in
theorem not_wy : ¬ w < y := fun h => H.not_xy (H.xw.trans h)

-- For the second injection w<y is the old rank comparison, not an
-- order relation; y<w must therefore also be impossible in this case.
abbrev A : Type _ := {e : Ranking P // e.rank y < e.rank x ∧ e.rank x < e.rank w}
abbrev B : Type _ := {e : Ranking P // e.rank x < e.rank y ∧ e.rank y < e.rank w}
abbrev C : Type _ := {e : Ranking P // e.rank x < e.rank w ∧ e.rank w < e.rank y}

private def swapYX (e : A (P:=P) (x:=x) (y:=y) (w:=w)) : Ranking P :=
  swapForward e.1 y x H.xy.symm H.not_yx H.not_xy e.2.1
    (fun {v} hv => e.1.respects ((H.upper v).2 (Or.inl hv)))
    (fun {u} hu => e.1.respects ((H.lower u).1 hu))

private def swapXY (e : B (P:=P) (x:=x) (y:=y) (w:=w)) : Ranking P :=
  swapForward e.1 x y H.xy H.not_xy H.not_yx e.2.1
    (fun {v} hv => ((H.upper v).1 hv).elim (fun h => e.1.respects h) (fun h => h.symm ▸ e.2.2))
    (fun {u} hu => e.1.respects ((H.lower u).2 hu))

/-- The first two order classes have the same cardinality, by swapping x and y. -/
def ABEquiv : A (P:=P) (x:=x) (y:=y) (w:=w) ≃ B (P:=P) (x:=x) (y:=y) (w:=w) where
  toFun e := ⟨H.swapYX e, by
    simp only [swapYX, swapForward_rank, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne H.yw.symm (ne_of_gt H.xw)]
    exact e.2⟩
  invFun e := ⟨H.swapXY e, by
    simp only [swapXY, swapForward_rank, Equiv.swap_apply_right, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (ne_of_gt H.xw) H.yw.symm]
    exact e.2⟩
  left_inv e := by
    apply Subtype.ext
    ext v
    simp only [swapXY, swapYX, swapForward_rank, Equiv.swap_comm x y, Equiv.swap_apply_self]
  right_inv e := by
    apply Subtype.ext
    ext v
    simp only [swapXY, swapYX, swapForward_rank, Equiv.swap_comm x y, Equiv.swap_apply_self]

private def swapWY (e : C (P:=P) (x:=x) (y:=y) (w:=w)) : Ranking P :=
  swapForward e.1 w y H.yw.symm H.not_wy
    (fun hyw => lt_asymm e.2.2 (e.1.respects hyw)) e.2.2
    (fun {v} hv => e.1.respects (H.above v hv))
    (fun {u} hu => (e.1.respects ((H.lower u).2 hu)).trans e.2.1)

/-- Swapping w and y injects the third order class into the second. -/
def CBEmbedding : C (P:=P) (x:=x) (y:=y) (w:=w) ↪ B (P:=P) (x:=x) (y:=y) (w:=w) where
  toFun e := ⟨H.swapWY e, by
    simp only [swapWY, swapForward_rank, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (ne_of_lt H.xw) H.xy]
    exact e.2⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    apply Ranking.ext_rank
    intro v
    have h' := congrArg (fun g : B (P:=P) (x:=x) (y:=y) (w:=w) =>
      g.1.rank (Equiv.swap w y v)) h
    simpa [swapWY, Equiv.swap_apply_self] using h'

/-- Exactly one of the three admissible relative orders holds in every ranking. -/
def partition : Ranking P ≃
    A (P:=P) (x:=x) (y:=y) (w:=w) ⊕
      (B (P:=P) (x:=x) (y:=y) (w:=w) ⊕ C (P:=P) (x:=x) (y:=y) (w:=w)) where
  toFun e :=
    if ha : e.rank y < e.rank x then Sum.inl ⟨e, ha, e.respects H.xw⟩
    else if hb : e.rank y < e.rank w then
      Sum.inr (Sum.inl ⟨e, lt_of_le_of_ne (le_of_not_gt ha)
        (fun he => H.xy (e.rank.injective he)), hb⟩)
    else Sum.inr (Sum.inr ⟨e, e.respects H.xw, lt_of_le_of_ne (le_of_not_gt hb)
      (fun he => H.yw.symm (e.rank.injective he))⟩)
  invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  left_inv e := by
    dsimp only
    by_cases h : e.rank y < e.rank x
    · rw [dite_eq_left h]
      rfl
    · rw [dite_eq_right h]
      by_cases h' : e.rank y < e.rank w
      · rw [dite_eq_left h']
        rfl
      · rw [dite_eq_right h']
        rfl
  right_inv z := by
    rcases z with ha | hb | hc
    · dsimp only [Sum.elim]
      rw [dite_eq_left ha.2.1]
    · dsimp only [Sum.elim]
      rw [dite_eq_right (not_lt_of_gt hb.2.1), dite_eq_left hb.2.2]
    · dsimp only [Sum.elim]
      rw [dite_eq_right (not_lt_of_gt (hc.2.1.trans hc.2.2)),
        dite_eq_right (not_lt_of_gt hc.2.2)]


/-- Forgetting the automatically true inequality `x<w` identifies
class A with the full event that y precedes x. -/
def earlyEquiv :
    {e : Ranking P // e.rank y < e.rank x} ≃ A (P:=P) (x:=x) (y:=y) (w:=w) where
  toFun e := ⟨e.1, e.2, e.1.respects H.xw⟩
  invFun e := ⟨e.1,e.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq P] in
theorem ranking_nonempty : Nonempty (Ranking P) := by
  classical
  let : Fintype (LinearExtension P) := inferInstanceAs (Fintype P)
  let e := Fintype.orderIsoFinOfCardEq (LinearExtension P) (show
    Fintype.card (LinearExtension P) = Fintype.card P from rfl)
  exact ⟨⟨e.symm.toEquiv, fun {_ _} huv => e.symm.strictMono
    (lt_of_le_of_ne (toLinearExtension.monotone huv.le) huv.ne)⟩⟩

include H in
/-- Integer bounds eliminate normalization and continue to be useful
as finite count certificates. -/
theorem count_bounds :
    let a := Nat.card {e : Ranking P // e.rank y < e.rank x}
    let total := Nat.card (Ranking P)
    2 * a ≤ total ∧ total ≤ 3 * a := by
  have ha := Nat.card_congr H.earlyEquiv
  have hab := Nat.card_congr H.ABEquiv
  have hc := Nat.card_le_card_of_injective _ H.CBEmbedding.injective
  have ht := Nat.card_congr H.partition
  rw [Nat.card_sum, Nat.card_sum] at ht
  dsimp
  omega

include H in
/-- Uniform linear-extension probability for the y-before-x event. -/
theorem probability_bounds :
    (1/3 : ℚ) ≤ (Nat.card {e : Ranking P // e.rank y < e.rank x} : ℚ) /
      Nat.card (Ranking P) ∧
    (Nat.card {e : Ranking P // e.rank y < e.rank x} : ℚ) /
      Nat.card (Ranking P) ≤ 1/2 := by
  have := ranking_nonempty (P:=P)
  have hp : (0:ℚ) < Nat.card (Ranking P) := by exact_mod_cast Nat.card_pos
  obtain ⟨hl, hu⟩ := H.count_bounds
  have hl' : 2 * (Nat.card {e : Ranking P // e.rank y < e.rank x} : ℚ) ≤
      Nat.card (Ranking P) := by exact_mod_cast hl
  have hu' : (Nat.card (Ranking P) : ℚ) ≤
      3 * Nat.card {e : Ranking P // e.rank y < e.rank x} := by exact_mod_cast hu
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩

end Separator
end PosetSeparatorSwap

#print axioms PosetSeparatorSwap.swapForward
#print axioms PosetSeparatorSwap.Separator.ABEquiv
#print axioms PosetSeparatorSwap.Separator.CBEmbedding
#print axioms PosetSeparatorSwap.Separator.partition
#print axioms PosetSeparatorSwap.Separator.count_bounds
#print axioms PosetSeparatorSwap.Separator.probability_bounds
