import MathProofs.DesignatedAntichainBalance.UnilateralPin
import MathProofs.DesignatedAntichainBalance.RegularHammock
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Sharp Unilateral Family, Private-Cohort Common-Gate Bound, and Split-Six Balance

Proves the following results for finite posets.
- **Section 1 (`TwoStar`)**: the sharp unilateral cap-two family `TwoStar b` (`1 ⊔ Star_b ⊔
  Star_{2b+2}`), proving `IsUnilateralTriple (twoStarT b)`, `¬ HasStrictBalance (twoStarT b)` for
  `1 ≤ b`, `pinProb (twoStarT b) (twoStar2 b) = b / (3 * (3 * b + 4))`, and convergence to `1 / 9`
  as `b → ∞`.
- **Section 2–3 (`HasPrivateCohortsCommonGate`)**: pure-polynomial 2D integral bounds and
  order-polytope Fubini factorization proving `private_cohort_common_gate_pin_le`:
  `pinProb T (σ 2).1 ≤ 8 / 45` for a canonical order of a private-cohort triple with common gates.
- **Section 4 (`IsSplitSix`)**: exact cross-bias identity
  `signedBias a b = prob (fun L => IsPinned A a L ∨ IsUpperPinned B b L)`, union bound
  `|signedBias a b| ≤ pinProb A a + upperPinProb B b`, `OrderDual` transfer, a strict
  cross margin above 3/8 in the pair-free case without an internal strict pair, and sufficient
  conditions for balance (small pin, unomitted label, mixed medium `M ≤ 21`, mixed high
  `M ≥ 2500`, both high `M ≥ 2^24`, and mixed private-cohort common-gate).
-/

namespace DesignatedAntichainBalance

open Finset MeasureTheory Set PosetSharedMiddle
open scoped ENNReal Pointwise

/-! ## Section 1: Sharp Unilateral `1 / 9` Family (`TwoStar b`) -/

section TwoStarFamily

/-- A star poset with `m` pairwise-incomparable leaves strictly below one top element. -/
abbrev StarPoset (m : ℕ) := AddTop (FlatPoset (Fin m))

/-- The unilateral cap-two family `1 ⊔ Star_b ⊔ Star_{2b+2}` on `3b + 5` elements. -/
abbrev TwoStar (b : ℕ) :=
  SumDisjoint (FlatPoset Unit) (SumDisjoint (StarPoset b) (StarPoset (2 * b + 2)))

/-- Canonical first designated label (the isolated vertex). -/
def twoStar0 (b : ℕ) : TwoStar b := ⟨.inl ⟨()⟩⟩

/-- Canonical second designated label (the top of `Star_b`). -/
def twoStar1 (b : ℕ) : TwoStar b := ⟨.inr ⟨.inl ⟨none⟩⟩⟩

/-- Canonical third designated label (the top of `Star_{2b+2}`). -/
def twoStar2 (b : ℕ) : TwoStar b := ⟨.inr ⟨.inr ⟨none⟩⟩⟩

/-- The designated antichain triple `{0, 1, 2}` inside `TwoStar b`. -/
def twoStarT (b : ℕ) : Finset (TwoStar b) := {twoStar0 b, twoStar1 b, twoStar2 b}

private lemma twoStar_ne01 (b : ℕ) : twoStar0 b ≠ twoStar1 b := by
  intro h; cases congrArg SumDisjoint.val h

private lemma twoStar_ne02 (b : ℕ) : twoStar0 b ≠ twoStar2 b := by
  intro h; cases congrArg SumDisjoint.val h

private lemma twoStar_ne12 (b : ℕ) : twoStar1 b ≠ twoStar2 b := by
  intro h
  have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
  cases congrArg SumDisjoint.val h1

private lemma twoStar_card_star (m : ℕ) : Fintype.card (StarPoset m) = m + 1 := by
  have h1 : Fintype.card (StarPoset m) = Fintype.card (Option (FlatPoset (Fin m))) :=
    Fintype.card_congr ⟨AddTop.val, AddTop.mk, fun _ => rfl, fun _ => rfl⟩
  have h2 : Fintype.card (FlatPoset (Fin m)) = m := by
    rw [Fintype.card_congr ⟨FlatPoset.val, FlatPoset.mk, fun _ => rfl, fun _ => rfl⟩,
      Fintype.card_fin]
  rw [h1, Fintype.card_option, h2]

private lemma twoStar_card_linExt_star (m : ℕ) :
    Nat.card (LinExt (StarPoset m)) = m.factorial := by
  rw [card_linExt_addTop, card_linExt_flatPoset, Fintype.card_fin]

private lemma twoStar_card_sum {P Q : Type*} [Fintype P] [Fintype Q] :
    Fintype.card (SumDisjoint P Q) = Fintype.card P + Fintype.card Q := by
  rw [Fintype.card_congr ⟨SumDisjoint.val, SumDisjoint.mk, fun _ => rfl, fun _ => rfl⟩,
    Fintype.card_sum]

private lemma twoStar_card_flat {X : Type*} [Fintype X] :
    Fintype.card (FlatPoset X) = Fintype.card X :=
  Fintype.card_congr ⟨FlatPoset.val, FlatPoset.mk, fun _ => rfl, fun _ => rfl⟩

private lemma twoStar_card_addTop {P : Type*} [Fintype P] :
    Fintype.card (AddTop P) = Fintype.card P + 1 := by
  rw [Fintype.card_congr ⟨AddTop.val, AddTop.mk, fun _ => rfl, fun _ => rfl⟩, Fintype.card_option]

private lemma card_linExt_twoStar (b : ℕ) :
    Nat.card (LinExt (TwoStar b)) =
      (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial * (2 * b + 2).factorial := by
  rw [card_linExt_sumDisjoint, card_linExt_sumDisjoint, card_linExt_flatPoset,
    twoStar_card_linExt_star, twoStar_card_linExt_star, twoStar_card_flat, Fintype.card_unit,
    twoStar_card_sum, twoStar_card_star, twoStar_card_star]
  have h1 : 1 + (b + 1 + (2 * b + 2 + 1)) = 3 * b + 5 := by omega
  have h2 : b + 1 + (2 * b + 2 + 1) = 3 * b + 4 := by omega
  rw [h1, h2, Nat.choose_one_right, Nat.factorial_one, mul_one]
  ring

private lemma twoStar_lowerDist_iff (b : ℕ) (x : TwoStar b) :
    x ∈ lowerDist (twoStarT b) ↔
      (∃ i : Fin b, x = ⟨.inr ⟨.inl ⟨some ⟨i⟩⟩⟩⟩) ∨
      (∃ j : Fin (2 * b + 2), x = ⟨.inr ⟨.inr ⟨some ⟨j⟩⟩⟩⟩) := by
  rw [mem_lowerDist]
  rcases x with ⟨⟨u⟩ | ⟨⟨none | ⟨⟨i⟩⟩⟩ | ⟨none | ⟨⟨j⟩⟩⟩⟩⟩
  · constructor
    · rintro ⟨hnot, _⟩; exact False.elim (hnot (by simp [twoStarT, twoStar0]))
    · rintro (⟨i, h⟩ | ⟨j, h⟩) <;> cases congrArg SumDisjoint.val h
  · constructor
    · rintro ⟨hnot, _⟩; exact False.elim (hnot (by simp [twoStarT, twoStar1]))
    · rintro (⟨i, h⟩ | ⟨j, h⟩)
      · have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
        have h2 := Sum.inl.inj (congrArg SumDisjoint.val h1)
        cases congrArg AddTop.val h2
      · have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
        cases congrArg SumDisjoint.val h1
  · constructor
    · intro _; exact Or.inl ⟨i, rfl⟩
    · intro _
      refine ⟨?_, twoStar1 b, by simp [twoStarT], ?_⟩
      · simp only [twoStarT, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · cases congrArg SumDisjoint.val h
        · have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
          have h2 := Sum.inl.inj (congrArg SumDisjoint.val h1)
          cases congrArg AddTop.val h2
        · have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
          cases congrArg SumDisjoint.val h1
      · change True; trivial
  · constructor
    · rintro ⟨hnot, _⟩; exact False.elim (hnot (by simp [twoStarT, twoStar2]))
    · rintro (⟨i, h⟩ | ⟨j, h⟩)
      · have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
        cases congrArg SumDisjoint.val h1
      · have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
        have h2 := Sum.inr.inj (congrArg SumDisjoint.val h1)
        cases congrArg AddTop.val h2
  · constructor
    · intro _; exact Or.inr ⟨j, rfl⟩
    · intro _
      refine ⟨?_, twoStar2 b, by simp [twoStarT], ?_⟩
      · simp only [twoStarT, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · cases congrArg SumDisjoint.val h
        · have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
          cases congrArg SumDisjoint.val h1
        · have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
          have h2 := Sum.inr.inj (congrArg SumDisjoint.val h1)
          cases congrArg AddTop.val h2
      · change True; trivial

private lemma twoStar_upperDist_empty (b : ℕ) : upperDist (twoStarT b) = ∅ := by
  ext x
  simp only [mem_upperDist, Finset.notMem_empty, iff_false, not_and, not_exists]
  intro _ t ht hlt
  simp only [twoStarT, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;>
    rcases x with ⟨⟨u⟩ | ⟨⟨none | ⟨⟨i⟩⟩⟩ | ⟨none | ⟨⟨j⟩⟩⟩⟩⟩ <;> exact hlt

/-- `twoStarT b` is a unilateral cap-two designated antichain triple for every `b : ℕ`. -/
theorem twoStar_isUnilateralTriple (b : ℕ) : IsUnilateralTriple (twoStarT b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    simp only [Finset.mem_coe, twoStarT, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact ⟨fun h => h, fun h => h⟩
  · simp only [twoStarT]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [twoStar_ne12]
    · simp [twoStar_ne01, twoStar_ne02]
  · intro d hd
    have hsub : omissionSet (twoStarT b) d ⊆ twoStarT b := fun t ht => (mem_omissionSet.1 ht).1
    obtain ⟨_, t, ht, hdt⟩ := mem_lowerDist.1 hd
    have ht_not : t ∉ omissionSet (twoStarT b) d := fun hm => (mem_omissionSet.1 hm).2.1 hdt.le
    have hss : omissionSet (twoStarT b) d ⊂ twoStarT b :=
      Finset.ssubset_iff_of_subset hsub |>.2 ⟨t, ht, ht_not⟩
    have hlt := Finset.card_lt_card hss
    have hc : (twoStarT b).card = 3 := by
      simp only [twoStarT]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [twoStar_ne12]
      · simp [twoStar_ne01, twoStar_ne02]
    omega
  · intro u hu; rw [twoStar_upperDist_empty] at hu; exact False.elim (Finset.notMem_empty u hu)

private lemma twoStar_card_before_01 (b : ℕ) :
    Nat.card {L : LinExt (TwoStar b) // L.Before (twoStar0 b) (twoStar1 b)} =
      Nat.choose (3 * b + 5) (b + 2) * (b + 1).factorial * (2 * b + 2).factorial := by
  let P := SumDisjoint (AddTop (SumDisjoint (FlatPoset Unit) (FlatPoset (Fin b))))
    (StarPoset (2 * b + 2))
  let toP : TwoStar b → P := fun x =>
    match x.val with
    | .inl u => ⟨.inl ⟨some ⟨.inl u⟩⟩⟩
    | .inr ⟨.inl ⟨none⟩⟩ => ⟨.inl ⟨none⟩⟩
    | .inr ⟨.inl ⟨some i⟩⟩ => ⟨.inl ⟨some ⟨.inr i⟩⟩⟩
    | .inr ⟨.inr y⟩ => ⟨.inr y⟩
  let ofP : P → TwoStar b := fun y =>
    match y.val with
    | .inl ⟨none⟩ => twoStar1 b
    | .inl ⟨some ⟨.inl u⟩⟩ => ⟨.inl u⟩
    | .inl ⟨some ⟨.inr i⟩⟩ => ⟨.inr ⟨.inl ⟨some i⟩⟩⟩
    | .inr z => ⟨.inr ⟨.inr z⟩⟩
  have hL : Function.LeftInverse ofP toP := by
    rintro ⟨u | ⟨⟨none | i⟩ | z⟩⟩ <;> rfl
  have hR : Function.RightInverse ofP toP := by
    rintro ⟨⟨none | ⟨u | i⟩⟩ | z⟩ <;> rfl
  let e : TwoStar b ≃ P := ⟨toP, ofP, hL, hR⟩
  have hcard : Fintype.card (TwoStar b) = Fintype.card P := Fintype.card_congr e
  have hlt_to : ∀ x y : TwoStar b, x < y → e x < e y := by
    rintro ⟨ux | ⟨⟨none | ix⟩ | zx⟩⟩ ⟨uy | ⟨⟨none | iy⟩ | zy⟩⟩ h <;>
      first | exact h | exact False.elim h
  have hlt_of : ∀ a b' : P, a < b' →
      e.symm a < e.symm b' ∨ (e.symm a = twoStar0 b ∧ e.symm b' = twoStar1 b) := by
    rintro ⟨⟨none | ⟨ua | ia⟩⟩ | za⟩ ⟨⟨none | ⟨ub | ib⟩⟩ | zb⟩ h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · right; exact ⟨by rcases ua with ⟨⟨⟩⟩; rfl, rfl⟩
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · left; trivial
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · left; exact h
  have h01P : e (twoStar0 b) < e (twoStar1 b) := trivial
  let eqv : {L : LinExt (TwoStar b) // L.Before (twoStar0 b) (twoStar1 b)} ≃ LinExt P :=
    { toFun := fun ⟨L, h01⟩ =>
        ⟨(e.symm.trans L.1).trans (finCongr hcard), fun a b' hab => by
          change (L.1 (e.symm a)).val < (L.1 (e.symm b')).val
          rcases hlt_of a b' hab with h | ⟨ha, hb⟩
          · exact L.2 h
          · rw [ha, hb]; exact h01⟩
      invFun := fun L =>
        ⟨⟨(e.trans L.1).trans (finCongr hcard.symm), fun x y hxy => by
            change (L.1 (e x)).val < (L.1 (e y)).val; exact L.2 (hlt_to x y hxy)⟩,
          by change (L.1 (e (twoStar0 b))).val < (L.1 (e (twoStar1 b))).val; exact L.2 h01P⟩
      left_inv := fun ⟨L, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e.symm (e x))).val = (L.1 x).val; rw [e.symm_apply_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
        change (L.1 (e (e.symm a))).val = (L.1 a).val; rw [e.apply_symm_apply] }
  rw [Nat.card_congr eqv, card_linExt_sumDisjoint, card_linExt_addTop, card_linExt_sumDisjoint,
    card_linExt_flatPoset, card_linExt_flatPoset, twoStar_card_linExt_star,
    twoStar_card_addTop, twoStar_card_sum, twoStar_card_flat, twoStar_card_flat,
    twoStar_card_star, Fintype.card_unit, Fintype.card_fin]
  have h1 : 1 + b + 1 + (2 * b + 2 + 1) = 3 * b + 5 := by omega
  have h2 : 1 + b + 1 = b + 2 := by omega
  have h3 : 1 + b = b + 1 := by omega
  rw [h1, h2, h3, Nat.choose_one_right, Nat.factorial_one, mul_one, ← Nat.factorial_succ]

private lemma twoStar_card_before_02 (b : ℕ) :
    Nat.card {L : LinExt (TwoStar b) // L.Before (twoStar0 b) (twoStar2 b)} =
      Nat.choose (3 * b + 5) (b + 1) * b.factorial * (2 * b + 3).factorial := by
  let P := SumDisjoint (StarPoset b)
    (AddTop (SumDisjoint (FlatPoset Unit) (FlatPoset (Fin (2 * b + 2)))))
  let toP : TwoStar b → P := fun x =>
    match x.val with
    | .inl u => ⟨.inr ⟨some ⟨.inl u⟩⟩⟩
    | .inr ⟨.inl y⟩ => ⟨.inl y⟩
    | .inr ⟨.inr ⟨none⟩⟩ => ⟨.inr ⟨none⟩⟩
    | .inr ⟨.inr ⟨some j⟩⟩ => ⟨.inr ⟨some ⟨.inr j⟩⟩⟩
  let ofP : P → TwoStar b := fun y =>
    match y.val with
    | .inl z => ⟨.inr ⟨.inl z⟩⟩
    | .inr ⟨none⟩ => twoStar2 b
    | .inr ⟨some ⟨.inl u⟩⟩ => ⟨.inl u⟩
    | .inr ⟨some ⟨.inr j⟩⟩ => ⟨.inr ⟨.inr ⟨some j⟩⟩⟩
  have hL : Function.LeftInverse ofP toP := by
    rintro ⟨u | ⟨z | ⟨none | j⟩⟩⟩ <;> rfl
  have hR : Function.RightInverse ofP toP := by
    rintro ⟨z | ⟨none | ⟨u | j⟩⟩⟩ <;> rfl
  let e : TwoStar b ≃ P := ⟨toP, ofP, hL, hR⟩
  have hcard : Fintype.card (TwoStar b) = Fintype.card P := Fintype.card_congr e
  have hlt_to : ∀ x y : TwoStar b, x < y → e x < e y := by
    rintro ⟨ux | ⟨zx | ⟨none | jx⟩⟩⟩ ⟨uy | ⟨zy | ⟨none | jy⟩⟩⟩ h <;>
      first | exact h | exact False.elim h
  have hlt_of : ∀ a b' : P, a < b' →
      e.symm a < e.symm b' ∨ (e.symm a = twoStar0 b ∧ e.symm b' = twoStar2 b) := by
    rintro ⟨za | ⟨none | ⟨ua | ja⟩⟩⟩ ⟨zb | ⟨none | ⟨ub | jb⟩⟩⟩ h
    · left; exact h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · right; exact ⟨by rcases ua with ⟨⟨⟩⟩; rfl, rfl⟩
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · left; trivial
    · exact False.elim h
    · exact False.elim h
  have h02P : e (twoStar0 b) < e (twoStar2 b) := trivial
  let eqv : {L : LinExt (TwoStar b) // L.Before (twoStar0 b) (twoStar2 b)} ≃ LinExt P :=
    { toFun := fun ⟨L, h02⟩ =>
        ⟨(e.symm.trans L.1).trans (finCongr hcard), fun a b' hab => by
          change (L.1 (e.symm a)).val < (L.1 (e.symm b')).val
          rcases hlt_of a b' hab with h | ⟨ha, hb⟩
          · exact L.2 h
          · rw [ha, hb]; exact h02⟩
      invFun := fun L =>
        ⟨⟨(e.trans L.1).trans (finCongr hcard.symm), fun x y hxy => by
            change (L.1 (e x)).val < (L.1 (e y)).val; exact L.2 (hlt_to x y hxy)⟩,
          by change (L.1 (e (twoStar0 b))).val < (L.1 (e (twoStar2 b))).val; exact L.2 h02P⟩
      left_inv := fun ⟨L, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e.symm (e x))).val = (L.1 x).val; rw [e.symm_apply_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
        change (L.1 (e (e.symm a))).val = (L.1 a).val; rw [e.apply_symm_apply] }
  rw [Nat.card_congr eqv, card_linExt_sumDisjoint, twoStar_card_linExt_star, card_linExt_addTop,
    card_linExt_sumDisjoint, card_linExt_flatPoset, card_linExt_flatPoset,
    twoStar_card_star, twoStar_card_addTop, twoStar_card_sum, twoStar_card_flat,
    twoStar_card_flat, Fintype.card_unit, Fintype.card_fin]
  have h1 : b + 1 + (1 + (2 * b + 2) + 1) = 3 * b + 5 := by omega
  have h2 : 1 + (2 * b + 2) = 2 * b + 3 := by omega
  rw [h1, h2, Nat.choose_one_right, Nat.factorial_one, mul_one, ← Nat.factorial_succ]

private lemma twoStar_card_before_12 (b : ℕ) :
    Nat.card {L : LinExt (TwoStar b) // L.Before (twoStar1 b) (twoStar2 b)} =
      (3 * b + 5) * Nat.choose (3 * b + 3) (b + 1) * b.factorial * (2 * b + 2).factorial := by
  let P := SumDisjoint (FlatPoset Unit)
    (AddTop (SumDisjoint (StarPoset b) (FlatPoset (Fin (2 * b + 2)))))
  let toP : TwoStar b → P := fun x =>
    match x.val with
    | .inl u => ⟨.inl u⟩
    | .inr ⟨.inl y⟩ => ⟨.inr ⟨some ⟨.inl y⟩⟩⟩
    | .inr ⟨.inr ⟨none⟩⟩ => ⟨.inr ⟨none⟩⟩
    | .inr ⟨.inr ⟨some j⟩⟩ => ⟨.inr ⟨some ⟨.inr j⟩⟩⟩
  let ofP : P → TwoStar b := fun y =>
    match y.val with
    | .inl u => ⟨.inl u⟩
    | .inr ⟨none⟩ => twoStar2 b
    | .inr ⟨some ⟨.inl z⟩⟩ => ⟨.inr ⟨.inl z⟩⟩
    | .inr ⟨some ⟨.inr j⟩⟩ => ⟨.inr ⟨.inr ⟨some j⟩⟩⟩
  have hL : Function.LeftInverse ofP toP := by
    rintro ⟨u | ⟨z | ⟨none | j⟩⟩⟩ <;> rfl
  have hR : Function.RightInverse ofP toP := by
    rintro ⟨u | ⟨none | ⟨z | j⟩⟩⟩ <;> rfl
  let e : TwoStar b ≃ P := ⟨toP, ofP, hL, hR⟩
  have hcard : Fintype.card (TwoStar b) = Fintype.card P := Fintype.card_congr e
  have hlt_to : ∀ x y : TwoStar b, x < y → e x < e y := by
    rintro ⟨ux | ⟨zx | ⟨none | jx⟩⟩⟩ ⟨uy | ⟨zy | ⟨none | jy⟩⟩⟩ h <;>
      first | exact h | exact False.elim h
  have hlt_of : ∀ a b' : P, a < b' →
      e.symm a < e.symm b' ∨
      (e.symm a ≤ twoStar1 b ∧ e.symm b' = twoStar2 b) := by
    rintro ⟨ua | ⟨none | ⟨za | ja⟩⟩⟩ ⟨ub | ⟨none | ⟨zb | jb⟩⟩⟩ h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · right
      refine ⟨?_, rfl⟩
      rcases za with ⟨none | i⟩ <;> trivial
    · left; exact h
    · exact False.elim h
    · exact False.elim h
    · left; trivial
    · exact False.elim h
    · exact False.elim h
  have h12P : e (twoStar1 b) < e (twoStar2 b) := trivial
  let eqv : {L : LinExt (TwoStar b) // L.Before (twoStar1 b) (twoStar2 b)} ≃ LinExt P :=
    { toFun := fun ⟨L, h12⟩ =>
        ⟨(e.symm.trans L.1).trans (finCongr hcard), fun a b' hab => by
          change (L.1 (e.symm a)).val < (L.1 (e.symm b')).val
          rcases hlt_of a b' hab with h | ⟨ha, hb⟩
          · exact L.2 h
          · rw [hb]
            rcases eq_or_lt_of_le ha with heq | hlt
            · rw [heq]; exact h12
            · exact lt_trans (L.2 hlt) h12⟩
      invFun := fun L =>
        ⟨⟨(e.trans L.1).trans (finCongr hcard.symm), fun x y hxy => by
            change (L.1 (e x)).val < (L.1 (e y)).val; exact L.2 (hlt_to x y hxy)⟩,
          by change (L.1 (e (twoStar1 b))).val < (L.1 (e (twoStar2 b))).val; exact L.2 h12P⟩
      left_inv := fun ⟨L, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e.symm (e x))).val = (L.1 x).val; rw [e.symm_apply_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
        change (L.1 (e (e.symm a))).val = (L.1 a).val; rw [e.apply_symm_apply] }
  rw [Nat.card_congr eqv, card_linExt_sumDisjoint, card_linExt_flatPoset, card_linExt_addTop,
    card_linExt_sumDisjoint, twoStar_card_linExt_star, card_linExt_flatPoset,
    twoStar_card_flat, Fintype.card_unit, twoStar_card_addTop, twoStar_card_sum,
    twoStar_card_star, twoStar_card_flat, Fintype.card_fin]
  have h1 : 1 + (b + 1 + (2 * b + 2) + 1) = 3 * b + 5 := by omega
  have h2 : b + 1 + (2 * b + 2) = 3 * b + 3 := by omega
  rw [h1, h2, Nat.choose_one_right, Nat.factorial_one, mul_one]
  ring

private lemma twoStar_card_unpinned_21 (b : ℕ) :
    Nat.card {L : LinExt (TwoStar b) //
      L.Before (twoStar2 b) (twoStar1 b) ∧ ¬ IsPinned (twoStarT b) (twoStar2 b) L} =
      (3 * b + 5) * Nat.choose (3 * b + 2) b * b.factorial * (2 * b + 2).factorial := by
  let P := SumDisjoint (FlatPoset Unit)
    (AddTop (AddTop (SumDisjoint (FlatPoset (Fin b)) (FlatPoset (Fin (2 * b + 2))))))
  let toP : TwoStar b → P := fun x =>
    match x.val with
    | .inl u => ⟨.inl u⟩
    | .inr ⟨.inl ⟨none⟩⟩ => ⟨.inr ⟨none⟩⟩
    | .inr ⟨.inl ⟨some i⟩⟩ => ⟨.inr ⟨some ⟨some ⟨.inl i⟩⟩⟩⟩
    | .inr ⟨.inr ⟨none⟩⟩ => ⟨.inr ⟨some ⟨none⟩⟩⟩
    | .inr ⟨.inr ⟨some j⟩⟩ => ⟨.inr ⟨some ⟨some ⟨.inr j⟩⟩⟩⟩
  let ofP : P → TwoStar b := fun y =>
    match y.val with
    | .inl u => ⟨.inl u⟩
    | .inr ⟨none⟩ => twoStar1 b
    | .inr ⟨some ⟨none⟩⟩ => twoStar2 b
    | .inr ⟨some ⟨some ⟨.inl i⟩⟩⟩ => ⟨.inr ⟨.inl ⟨some i⟩⟩⟩
    | .inr ⟨some ⟨some ⟨.inr j⟩⟩⟩ => ⟨.inr ⟨.inr ⟨some j⟩⟩⟩
  have hL : Function.LeftInverse ofP toP := by
    rintro ⟨u | ⟨⟨none | i⟩ | ⟨none | j⟩⟩⟩ <;> rfl
  have hR : Function.RightInverse ofP toP := by
    rintro ⟨u | ⟨none | ⟨none | ⟨i | j⟩⟩⟩⟩ <;> rfl
  let e : TwoStar b ≃ P := ⟨toP, ofP, hL, hR⟩
  have hcard : Fintype.card (TwoStar b) = Fintype.card P := Fintype.card_congr e
  have hlt_to : ∀ x y : TwoStar b, x < y → e x < e y := by
    rintro ⟨ux | ⟨⟨none | ix⟩ | ⟨none | jx⟩⟩⟩ ⟨uy | ⟨⟨none | iy⟩ | ⟨none | jy⟩⟩⟩ h <;>
      first | exact False.elim h | trivial
  have hpred_of : ∀ (L : LinExt (TwoStar b)),
      L.Before (twoStar2 b) (twoStar1 b) → ¬ IsPinned (twoStarT b) (twoStar2 b) L →
      ∀ a b' : P, a < b' → (L.1 (e.symm a)).val < (L.1 (e.symm b')).val := by
    intro L h21 hnp a b' hab
    rcases a with ⟨ua | ⟨none | ⟨none | ⟨ia | ja⟩⟩⟩⟩ <;>
      rcases b' with ⟨ub | ⟨none | ⟨none | ⟨ib | jb⟩⟩⟩⟩
    all_goals first
      | exact False.elim hab
      | exact h21
      | exact L.2 (show (⟨.inr ⟨.inl ⟨some ia⟩⟩⟩ : TwoStar b) < twoStar1 b from trivial)
      | exact L.2 (show (⟨.inr ⟨.inr ⟨some ja⟩⟩⟩ : TwoStar b) < twoStar2 b from trivial)
      | exact lt_trans (L.2 (show (⟨.inr ⟨.inr ⟨some ja⟩⟩⟩ : TwoStar b) < twoStar2 b from trivial))
          h21
      | ( have hmem : (⟨.inr ⟨.inl ⟨some ia⟩⟩⟩ : TwoStar b) ∈ lowerDist (twoStarT b) :=
            (twoStar_lowerDist_iff b _).2 (Or.inl ⟨ia.val, rfl⟩)
          have hnb : ¬ L.Before (twoStar2 b) ⟨.inr ⟨.inl ⟨some ia⟩⟩⟩ :=
            fun h => hnp ⟨_, hmem, h⟩
          have hne : (⟨.inr ⟨.inl ⟨some ia⟩⟩⟩ : TwoStar b) ≠ twoStar2 b := by
            intro h; have h1 := Sum.inr.inj (congrArg SumDisjoint.val h)
            cases congrArg SumDisjoint.val h1
          exact (L.before_or_before hne).resolve_right hnb )
  let eqv : {L : LinExt (TwoStar b) //
      L.Before (twoStar2 b) (twoStar1 b) ∧ ¬ IsPinned (twoStarT b) (twoStar2 b) L} ≃ LinExt P :=
    { toFun := fun ⟨L, h21, hnp⟩ =>
        ⟨(e.symm.trans L.1).trans (finCongr hcard), hpred_of L h21 hnp⟩
      invFun := fun L =>
        ⟨⟨(e.trans L.1).trans (finCongr hcard.symm), fun x y hxy => by
            change (L.1 (e x)).val < (L.1 (e y)).val; exact L.2 (hlt_to x y hxy)⟩,
          by
            change (L.1 (e (twoStar2 b))).val < (L.1 (e (twoStar1 b))).val
            exact L.2 (show e (twoStar2 b) < e (twoStar1 b) from trivial),
          by
            rintro ⟨d, hd, hbd⟩
            rcases (twoStar_lowerDist_iff b d).1 hd with ⟨i, rfl⟩ | ⟨j, rfl⟩
            · have hlt : (L.1 (e ⟨.inr ⟨.inl ⟨some ⟨i⟩⟩⟩⟩)).val < (L.1 (e (twoStar2 b))).val :=
                L.2 (show e ⟨.inr ⟨.inl ⟨some ⟨i⟩⟩⟩⟩ < e (twoStar2 b) from trivial)
              exact lt_asymm hlt hbd
            · have hlt : (L.1 (e ⟨.inr ⟨.inr ⟨some ⟨j⟩⟩⟩⟩)).val < (L.1 (e (twoStar2 b))).val :=
                L.2 (show e ⟨.inr ⟨.inr ⟨some ⟨j⟩⟩⟩⟩ < e (twoStar2 b) from trivial)
              exact lt_asymm hlt hbd⟩
      left_inv := fun ⟨L, _, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
        change (L.1 (e.symm (e x))).val = (L.1 x).val; rw [e.symm_apply_apply]
      right_inv := fun L => by
        apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
        change (L.1 (e (e.symm a))).val = (L.1 a).val; rw [e.apply_symm_apply] }
  rw [Nat.card_congr eqv, card_linExt_sumDisjoint, card_linExt_flatPoset, card_linExt_addTop,
    card_linExt_addTop, card_linExt_sumDisjoint, card_linExt_flatPoset, card_linExt_flatPoset,
    twoStar_card_flat, Fintype.card_unit, twoStar_card_addTop, twoStar_card_addTop,
    twoStar_card_sum, twoStar_card_flat, twoStar_card_flat, Fintype.card_fin, Fintype.card_fin]
  have h1 : 1 + (b + (2 * b + 2) + 1 + 1) = 3 * b + 5 := by omega
  have h2 : b + (2 * b + 2) = 3 * b + 2 := by omega
  rw [h1, h2, Nat.choose_one_right, Nat.factorial_one, mul_one]
  ring

private lemma choose_twoStar_ratio_01 (b : ℕ) :
    (b + 2) * Nat.choose (3 * b + 5) (b + 2) * (b + 1).factorial =
      (b + 1) * (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial := by
  have h1 : Nat.choose (3 * b + 5) (b + 2) * (b + 2) =
      (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) := by
    have := Nat.add_one_mul_choose_eq (3 * b + 4) (b + 1)
    linarith
  rw [Nat.factorial_succ]
  calc (b + 2) * Nat.choose (3 * b + 5) (b + 2) * ((b + 1) * b.factorial)
      = (Nat.choose (3 * b + 5) (b + 2) * (b + 2)) * ((b + 1) * b.factorial) := by ring
    _ = ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1)) * ((b + 1) * b.factorial) := by rw [h1]
    _ = (b + 1) * (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial := by ring

private lemma choose_twoStar_ratio_02 (b : ℕ) :
    (2 * b + 4) * Nat.choose (3 * b + 5) (b + 1) * (2 * b + 3).factorial =
      (2 * b + 3) * (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * (2 * b + 2).factorial := by
  have h1 : Nat.choose (3 * b + 5) (b + 1) * (2 * b + 4) =
      (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) := by
    have hsym1 := Nat.choose_symm (show b + 1 ≤ 3 * b + 5 by omega)
    have hsym2 := Nat.choose_symm (show b + 1 ≤ 3 * b + 4 by omega)
    have hsub1 : 3 * b + 5 - (b + 1) = 2 * b + 4 := by omega
    have hsub2 : 3 * b + 4 - (b + 1) = 2 * b + 3 := by omega
    rw [hsub1] at hsym1
    rw [hsub2] at hsym2
    rw [← hsym1, ← hsym2]
    have := Nat.add_one_mul_choose_eq (3 * b + 4) (2 * b + 3)
    linarith
  rw [Nat.factorial_succ]
  calc (2 * b + 4) * Nat.choose (3 * b + 5) (b + 1) * ((2 * b + 3) * (2 * b + 2).factorial)
      = (Nat.choose (3 * b + 5) (b + 1) * (2 * b + 4)) *
          ((2 * b + 3) * (2 * b + 2).factorial) := by ring
    _ = ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1)) *
          ((2 * b + 3) * (2 * b + 2).factorial) := by rw [h1]
    _ = (2 * b + 3) * (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) *
          (2 * b + 2).factorial := by ring

private lemma choose_twoStar_ratio_12 (b : ℕ) :
    (3 * b + 4) * Nat.choose (3 * b + 3) (b + 1) =
      (2 * b + 3) * Nat.choose (3 * b + 4) (b + 1) := by
  have hsym1 := Nat.choose_symm (show b + 1 ≤ 3 * b + 4 by omega)
  have hsym2 := Nat.choose_symm (show b + 1 ≤ 3 * b + 3 by omega)
  have hsub1 : 3 * b + 4 - (b + 1) = 2 * b + 3 := by omega
  have hsub2 : 3 * b + 3 - (b + 1) = 2 * b + 2 := by omega
  rw [hsub1] at hsym1
  rw [hsub2] at hsym2
  rw [← hsym1, ← hsym2]
  have := Nat.add_one_mul_choose_eq (3 * b + 3) (2 * b + 2)
  linarith

private lemma choose_twoStar_pin_nat (b : ℕ) :
    3 * (3 * b + 4) * (Nat.choose (3 * b + 4) (b + 1) -
      Nat.choose (3 * b + 3) (b + 1) - Nat.choose (3 * b + 2) b) =
      b * Nat.choose (3 * b + 4) (b + 1) := by
  cases b with
  | zero => decide
  | succ k =>
    have hpas1 : Nat.choose (3 * (k + 1) + 4) (k + 1 + 1) =
        Nat.choose (3 * (k + 1) + 3) (k + 1) + Nat.choose (3 * (k + 1) + 3) (k + 1 + 1) := by
      have := Nat.choose_succ_succ (3 * (k + 1) + 3) (k + 1)
      linarith
    have hpas2 : Nat.choose (3 * (k + 1) + 3) (k + 1) =
        Nat.choose (3 * (k + 1) + 2) k + Nat.choose (3 * (k + 1) + 2) (k + 1) := by
      have := Nat.choose_succ_succ (3 * (k + 1) + 2) k
      linarith
    have hdiff : Nat.choose (3 * (k + 1) + 4) (k + 1 + 1) -
        Nat.choose (3 * (k + 1) + 3) (k + 1 + 1) - Nat.choose (3 * (k + 1) + 2) (k + 1) =
        Nat.choose (3 * (k + 1) + 2) k := by omega
    rw [hdiff]
    have h1 : (3 * (k + 1) + 4) * Nat.choose (3 * (k + 1) + 3) (k + 1) =
        Nat.choose (3 * (k + 1) + 4) (k + 1 + 1) * (k + 2) := by
      have := Nat.add_one_mul_choose_eq (3 * (k + 1) + 3) (k + 1)
      linarith
    have h2 : (3 * (k + 1) + 3) * Nat.choose (3 * (k + 1) + 2) k =
        Nat.choose (3 * (k + 1) + 3) (k + 1) * (k + 1) := by
      have := Nat.add_one_mul_choose_eq (3 * (k + 1) + 2) k
      linarith
    have hmul : (k + 2) * (3 * (3 * (k + 1) + 4) * Nat.choose (3 * (k + 1) + 2) k) =
        (k + 2) * ((k + 1) * Nat.choose (3 * (k + 1) + 4) (k + 1 + 1)) := by
      calc (k + 2) * (3 * (3 * (k + 1) + 4) * Nat.choose (3 * (k + 1) + 2) k)
          = (3 * (k + 1) + 4) * ((3 * (k + 1) + 3) * Nat.choose (3 * (k + 1) + 2) k) := by ring
        _ = (3 * (k + 1) + 4) * (Nat.choose (3 * (k + 1) + 3) (k + 1) * (k + 1)) := by rw [h2]
        _ = ((3 * (k + 1) + 4) * Nat.choose (3 * (k + 1) + 3) (k + 1)) * (k + 1) := by ring
        _ = (Nat.choose (3 * (k + 1) + 4) (k + 1 + 1) * (k + 2)) * (k + 1) := by rw [h1]
        _ = (k + 2) * ((k + 1) * Nat.choose (3 * (k + 1) + 4) (k + 1 + 1)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 2) hmul

/-- Exact comparison probability `P[0 ≺ 1] = (b + 1) / (b + 2)` in `TwoStar b`. -/
theorem twoStar_prob_01 (b : ℕ) :
    prob (fun L : LinExt (TwoStar b) => L.Before (twoStar0 b) (twoStar1 b)) =
      ((b : ℝ) + 1) / ((b : ℝ) + 2) := by
  unfold prob
  rw [twoStar_card_before_01, card_linExt_twoStar]
  have hden : (0 : ℝ) < ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) *
      b.factorial * (2 * b + 2).factorial : ℕ) := by
    have hc : 0 < Nat.choose (3 * b + 4) (b + 1) := Nat.choose_pos (by omega)
    have hf1 : 0 < b.factorial := Nat.factorial_pos _
    have hf2 : 0 < (2 * b + 2).factorial := Nat.factorial_pos _
    positivity
  have hnat : (b + 2) * (Nat.choose (3 * b + 5) (b + 2) * (b + 1).factorial *
        (2 * b + 2).factorial) =
      (b + 1) * ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
        (2 * b + 2).factorial) := by
    have h := choose_twoStar_ratio_01 b
    calc (b + 2) * (Nat.choose (3 * b + 5) (b + 2) * (b + 1).factorial *
            (2 * b + 2).factorial)
        = ((b + 2) * Nat.choose (3 * b + 5) (b + 2) * (b + 1).factorial) *
            (2 * b + 2).factorial := by ring
      _ = ((b + 1) * (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial) *
            (2 * b + 2).factorial := by rw [h]
      _ = (b + 1) * ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
            (2 * b + 2).factorial) := by ring
  have hreal : ((b : ℝ) + 2) * ((Nat.choose (3 * b + 5) (b + 2) * (b + 1).factorial *
        (2 * b + 2).factorial : ℕ) : ℝ) =
      ((b : ℝ) + 1) * (((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
        (2 * b + 2).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_eq_div_iff hden.ne' (by positivity : (b : ℝ) + 2 ≠ 0)]
  linarith

/-- Exact comparison probability `P[0 ≺ 2] = (2b + 3) / (2b + 4)` in `TwoStar b`. -/
theorem twoStar_prob_02 (b : ℕ) :
    prob (fun L : LinExt (TwoStar b) => L.Before (twoStar0 b) (twoStar2 b)) =
      (2 * (b : ℝ) + 3) / (2 * (b : ℝ) + 4) := by
  unfold prob
  rw [twoStar_card_before_02, card_linExt_twoStar]
  have hden : (0 : ℝ) < ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) *
      b.factorial * (2 * b + 2).factorial : ℕ) := by
    have hc : 0 < Nat.choose (3 * b + 4) (b + 1) := Nat.choose_pos (by omega)
    have hf1 : 0 < b.factorial := Nat.factorial_pos _
    have hf2 : 0 < (2 * b + 2).factorial := Nat.factorial_pos _
    positivity
  have hnat : (2 * b + 4) * (Nat.choose (3 * b + 5) (b + 1) * b.factorial *
        (2 * b + 3).factorial) =
      (2 * b + 3) * ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
        (2 * b + 2).factorial) := by
    have h := choose_twoStar_ratio_02 b
    calc (2 * b + 4) * (Nat.choose (3 * b + 5) (b + 1) * b.factorial *
            (2 * b + 3).factorial)
        = ((2 * b + 4) * Nat.choose (3 * b + 5) (b + 1) * (2 * b + 3).factorial) *
            b.factorial := by ring
      _ = ((2 * b + 3) * (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) *
            (2 * b + 2).factorial) * b.factorial := by rw [h]
      _ = (2 * b + 3) * ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
            (2 * b + 2).factorial) := by ring
  have hreal : (2 * (b : ℝ) + 4) * ((Nat.choose (3 * b + 5) (b + 1) * b.factorial *
        (2 * b + 3).factorial : ℕ) : ℝ) =
      (2 * (b : ℝ) + 3) * (((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
        (2 * b + 2).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_eq_div_iff hden.ne' (by positivity : 2 * (b : ℝ) + 4 ≠ 0)]
  linarith

/-- Exact comparison probability `P[1 ≺ 2] = (2b + 3) / (3b + 4)` in `TwoStar b`. -/
theorem twoStar_prob_12 (b : ℕ) :
    prob (fun L : LinExt (TwoStar b) => L.Before (twoStar1 b) (twoStar2 b)) =
      (2 * (b : ℝ) + 3) / (3 * (b : ℝ) + 4) := by
  unfold prob
  rw [twoStar_card_before_12, card_linExt_twoStar]
  have hden : (0 : ℝ) < ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) *
      b.factorial * (2 * b + 2).factorial : ℕ) := by
    have hc : 0 < Nat.choose (3 * b + 4) (b + 1) := Nat.choose_pos (by omega)
    have hf1 : 0 < b.factorial := Nat.factorial_pos _
    have hf2 : 0 < (2 * b + 2).factorial := Nat.factorial_pos _
    positivity
  have hnat : (3 * b + 4) * ((3 * b + 5) * Nat.choose (3 * b + 3) (b + 1) * b.factorial *
        (2 * b + 2).factorial) =
      (2 * b + 3) * ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
        (2 * b + 2).factorial) := by
    have h := choose_twoStar_ratio_12 b
    calc (3 * b + 4) * ((3 * b + 5) * Nat.choose (3 * b + 3) (b + 1) * b.factorial *
            (2 * b + 2).factorial)
        = ((3 * b + 4) * Nat.choose (3 * b + 3) (b + 1)) *
            ((3 * b + 5) * b.factorial * (2 * b + 2).factorial) := by ring
      _ = ((2 * b + 3) * Nat.choose (3 * b + 4) (b + 1)) *
            ((3 * b + 5) * b.factorial * (2 * b + 2).factorial) := by rw [h]
      _ = (2 * b + 3) * ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
            (2 * b + 2).factorial) := by ring
  have hreal : (3 * (b : ℝ) + 4) * (((3 * b + 5) * Nat.choose (3 * b + 3) (b + 1) *
        b.factorial * (2 * b + 2).factorial : ℕ) : ℝ) =
      (2 * (b : ℝ) + 3) * (((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
        (2 * b + 2).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_eq_div_iff hden.ne' (by positivity : 3 * (b : ℝ) + 4 ≠ 0)]
  linarith

/-- For every `b ≥ 1`, `twoStarT b` has no strictly balanced pair (every canonical forward
probability is at least `2 / 3`). -/
theorem twoStar_not_strictBalance {b : ℕ} (hb : 1 ≤ b) :
    ¬ HasStrictBalance (twoStarT b) := by
  rintro ⟨x, hx, y, hy, hne, h1, h2⟩
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h01 : (2 : ℝ) / 3 ≤
      prob (fun L : LinExt (TwoStar b) => L.Before (twoStar0 b) (twoStar1 b)) := by
    rw [twoStar_prob_01, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h02 : (2 : ℝ) / 3 ≤
      prob (fun L : LinExt (TwoStar b) => L.Before (twoStar0 b) (twoStar2 b)) := by
    rw [twoStar_prob_02, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have h12 : (2 : ℝ) / 3 ≤
      prob (fun L : LinExt (TwoStar b) => L.Before (twoStar1 b) (twoStar2 b)) := by
    rw [twoStar_prob_12, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hs01 := prob_before_add (α := TwoStar b) (twoStar_ne01 b)
  have hs02 := prob_before_add (α := TwoStar b) (twoStar_ne02 b)
  have hs12 := prob_before_add (α := TwoStar b) (twoStar_ne12 b)
  simp only [twoStarT, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hne | linarith

/-- Exact canonical-last pin probability `pinProb (twoStarT b) (twoStar2 b) = b / (3(3b + 4))`. -/
theorem twoStar_pin_prob (b : ℕ) :
    pinProb (twoStarT b) (twoStar2 b) = (b : ℝ) / (3 * (3 * (b : ℝ) + 4)) := by
  classical
  let _ : Fintype (LinExt (TwoStar b)) := Fintype.ofFinite _
  have hpart : Nat.card {L : LinExt (TwoStar b) // ¬ IsPinned (twoStarT b) (twoStar2 b) L} =
      Nat.card {L : LinExt (TwoStar b) // L.Before (twoStar1 b) (twoStar2 b)} +
      Nat.card {L : LinExt (TwoStar b) //
        L.Before (twoStar2 b) (twoStar1 b) ∧ ¬ IsPinned (twoStarT b) (twoStar2 b) L} := by
    have heqv : {L : LinExt (TwoStar b) // ¬ IsPinned (twoStarT b) (twoStar2 b) L} ≃
        {L : LinExt (TwoStar b) // L.Before (twoStar1 b) (twoStar2 b)} ⊕
        {L : LinExt (TwoStar b) //
          L.Before (twoStar2 b) (twoStar1 b) ∧ ¬ IsPinned (twoStarT b) (twoStar2 b) L} :=
      { toFun := fun ⟨L, hnp⟩ =>
          if h12 : L.Before (twoStar1 b) (twoStar2 b) then .inl ⟨L, h12⟩
          else .inr ⟨L, (L.before_or_before (twoStar_ne12 b)).resolve_left h12, hnp⟩
        invFun := fun s =>
          match s with
          | .inl ⟨L, h12⟩ => ⟨L, by
              rintro ⟨d, hd, hbd⟩
              rcases (twoStar_lowerDist_iff b d).1 hd with ⟨i, rfl⟩ | ⟨j, rfl⟩
              · have h1 :=
                  L.2 (show (⟨.inr ⟨.inl ⟨some ⟨i⟩⟩⟩⟩ : TwoStar b) < twoStar1 b from trivial)
                exact lt_asymm (lt_trans h1 h12) hbd
              · have h2 :=
                  L.2 (show (⟨.inr ⟨.inr ⟨some ⟨j⟩⟩⟩⟩ : TwoStar b) < twoStar2 b from trivial)
                exact lt_asymm h2 hbd⟩
          | .inr ⟨L, _, hnp⟩ => ⟨L, hnp⟩
        left_inv := fun ⟨L, hnp⟩ => by
          by_cases h12 : L.Before (twoStar1 b) (twoStar2 b) <;> simp [h12]
        right_inv := fun s => by
          rcases s with ⟨L, h12⟩ | ⟨L, h21, hnp⟩
          · simp [h12]
          · have h12 : ¬ L.Before (twoStar1 b) (twoStar2 b) := L.before_asymm h21
            simp [h12] }
    rw [Nat.card_congr heqv, Nat.card_sum]
  have hcomp : Nat.card {L : LinExt (TwoStar b) // IsPinned (twoStarT b) (twoStar2 b) L} +
      Nat.card {L : LinExt (TwoStar b) // ¬ IsPinned (twoStarT b) (twoStar2 b) L} =
      Nat.card (LinExt (TwoStar b)) := by
    have heqv : {L : LinExt (TwoStar b) // IsPinned (twoStarT b) (twoStar2 b) L} ⊕
        {L : LinExt (TwoStar b) // ¬ IsPinned (twoStarT b) (twoStar2 b) L} ≃
        LinExt (TwoStar b) :=
      { toFun := fun s => match s with | .inl x => x.1 | .inr x => x.1
        invFun := fun L =>
          if h : IsPinned (twoStarT b) (twoStar2 b) L then .inl ⟨L, h⟩ else .inr ⟨L, h⟩
        left_inv := fun s => by
          rcases s with ⟨L, h⟩ | ⟨L, h⟩ <;> simp [h]
        right_inv := fun L => by
          by_cases h : IsPinned (twoStarT b) (twoStar2 b) L <;> simp [h] }
    rw [← Nat.card_sum, Nat.card_congr heqv]
  have hpin_card : Nat.card {L : LinExt (TwoStar b) // IsPinned (twoStarT b) (twoStar2 b) L} =
      (3 * b + 5) * (Nat.choose (3 * b + 4) (b + 1) -
        Nat.choose (3 * b + 3) (b + 1) - Nat.choose (3 * b + 2) b) *
      b.factorial * (2 * b + 2).factorial := by
    rw [hpart, twoStar_card_before_12, twoStar_card_unpinned_21, card_linExt_twoStar] at hcomp
    have hpas : Nat.choose (3 * b + 3) (b + 1) + Nat.choose (3 * b + 2) b ≤
        Nat.choose (3 * b + 4) (b + 1) := by
      have h1 : Nat.choose (3 * b + 4) (b + 1) =
          Nat.choose (3 * b + 3) b + Nat.choose (3 * b + 3) (b + 1) := by
        have := Nat.choose_succ_succ (3 * b + 3) b; linarith
      have h2 : Nat.choose (3 * b + 2) b ≤ Nat.choose (3 * b + 3) b :=
        Nat.choose_le_choose b (by omega)
      omega
    have hfactor : (3 * b + 5) * (Nat.choose (3 * b + 4) (b + 1) -
          Nat.choose (3 * b + 3) (b + 1) - Nat.choose (3 * b + 2) b) *
          b.factorial * (2 * b + 2).factorial +
        ((3 * b + 5) * Nat.choose (3 * b + 3) (b + 1) * b.factorial * (2 * b + 2).factorial +
         (3 * b + 5) * Nat.choose (3 * b + 2) b * b.factorial * (2 * b + 2).factorial) =
        (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial * (2 * b + 2).factorial := by
      have hadd : (Nat.choose (3 * b + 4) (b + 1) - Nat.choose (3 * b + 3) (b + 1) -
          Nat.choose (3 * b + 2) b) +
          (Nat.choose (3 * b + 3) (b + 1) + Nat.choose (3 * b + 2) b) =
          Nat.choose (3 * b + 4) (b + 1) := by omega
      calc (3 * b + 5) * (Nat.choose (3 * b + 4) (b + 1) -
              Nat.choose (3 * b + 3) (b + 1) - Nat.choose (3 * b + 2) b) *
              b.factorial * (2 * b + 2).factorial +
            ((3 * b + 5) * Nat.choose (3 * b + 3) (b + 1) * b.factorial *
                (2 * b + 2).factorial +
             (3 * b + 5) * Nat.choose (3 * b + 2) b * b.factorial * (2 * b + 2).factorial)
          = ((Nat.choose (3 * b + 4) (b + 1) - Nat.choose (3 * b + 3) (b + 1) -
              Nat.choose (3 * b + 2) b) +
              (Nat.choose (3 * b + 3) (b + 1) + Nat.choose (3 * b + 2) b)) *
              ((3 * b + 5) * b.factorial * (2 * b + 2).factorial) := by ring
        _ = Nat.choose (3 * b + 4) (b + 1) *
              ((3 * b + 5) * b.factorial * (2 * b + 2).factorial) := by rw [hadd]
        _ = (3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
              (2 * b + 2).factorial := by ring
    omega
  unfold pinProb prob
  rw [hpin_card, card_linExt_twoStar]
  have hden : (0 : ℝ) < ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) *
      b.factorial * (2 * b + 2).factorial : ℕ) := by
    have hc : 0 < Nat.choose (3 * b + 4) (b + 1) := Nat.choose_pos (by omega)
    have hf1 : 0 < b.factorial := Nat.factorial_pos _
    have hf2 : 0 < (2 * b + 2).factorial := Nat.factorial_pos _
    positivity
  have hnat : 3 * (3 * b + 4) * ((3 * b + 5) * (Nat.choose (3 * b + 4) (b + 1) -
        Nat.choose (3 * b + 3) (b + 1) - Nat.choose (3 * b + 2) b) *
        b.factorial * (2 * b + 2).factorial) =
      b * ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
        (2 * b + 2).factorial) := by
    have h := choose_twoStar_pin_nat b
    calc 3 * (3 * b + 4) * ((3 * b + 5) * (Nat.choose (3 * b + 4) (b + 1) -
            Nat.choose (3 * b + 3) (b + 1) - Nat.choose (3 * b + 2) b) *
            b.factorial * (2 * b + 2).factorial)
        = (3 * (3 * b + 4) * (Nat.choose (3 * b + 4) (b + 1) -
            Nat.choose (3 * b + 3) (b + 1) - Nat.choose (3 * b + 2) b)) *
            ((3 * b + 5) * b.factorial * (2 * b + 2).factorial) := by ring
      _ = (b * Nat.choose (3 * b + 4) (b + 1)) *
            ((3 * b + 5) * b.factorial * (2 * b + 2).factorial) := by rw [h]
      _ = b * ((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
            (2 * b + 2).factorial) := by ring
  have hreal : (3 * (3 * (b : ℝ) + 4)) * (((3 * b + 5) * (Nat.choose (3 * b + 4) (b + 1) -
        Nat.choose (3 * b + 3) (b + 1) - Nat.choose (3 * b + 2) b) *
        b.factorial * (2 * b + 2).factorial : ℕ) : ℝ) =
      (b : ℝ) * (((3 * b + 5) * Nat.choose (3 * b + 4) (b + 1) * b.factorial *
        (2 * b + 2).factorial : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [div_eq_div_iff hden.ne' (by positivity : 3 * (3 * (b : ℝ) + 4) ≠ 0)]
  linarith

/-- Sharpness of `1 / 9`: `pinProb (twoStarT b) (twoStar2 b) → 1 / 9` as `b → ∞`. -/
theorem twoStar_pin_tendsto_one_ninth :
    Filter.Tendsto (fun b : ℕ => pinProb (twoStarT b) (twoStar2 b))
      Filter.atTop (nhds ((1 : ℝ) / 9)) := by
  have heq : (fun b : ℕ => pinProb (twoStarT b) (twoStar2 b)) =
      fun b : ℕ => (1 : ℝ) / 9 - 4 / (9 * (3 * (b : ℝ) + 4)) := by
    ext b
    rw [twoStar_pin_prob b]
    have hpos : (3 * (b : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  rw [heq]
  have hzero : Filter.Tendsto (fun b : ℕ => (4 : ℝ) / (9 * (3 * (b : ℝ) + 4)))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / (27 * ε))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 4 / (27 * ε) < (n : ℝ) := lt_of_lt_of_le hN hnR
    have h2 : 4 < (n : ℝ) * (27 * ε) := (div_lt_iff₀ (by positivity : 0 < 27 * ε)).1 h1
    rw [div_lt_iff₀ (by positivity : 0 < 9 * (3 * (n : ℝ) + 4))]
    nlinarith
  have hsub := tendsto_const_nhds (x := (1 : ℝ) / 9) |>.sub hzero
  simpa using hsub

end TwoStarFamily

/-! ## Section 2: Pure-Polynomial 2D Integrals for Private Cohorts -/

section PrivateCohortIntegrals

/-- Comparison integral `∫_a^u ∫_x^u (min x b)^(p - 1) (min y b)^(q - 1) dy dx`. -/
noncomputable def cohortK (p q : ℕ) (a b u : ℝ) : ℝ :=
  ∫ x in a..u, (min x b) ^ (p - 1) * ∫ y in x..u, (min y b) ^ (q - 1)

/-- Diagonal subtraction integral `∫_a^u (min x b)^(p + q - 2) * (u - x) dx`. -/
noncomputable def cohortD (p q : ℕ) (a b u : ℝ) : ℝ :=
  ∫ x in a..u, (min x b) ^ (p + q - 2) * (u - x)

/-- Pin-difference integral
`∫_a^u ∫_x^u (min x b)^(p - 1) ((min y b)^(q - 1) - (min x b)^(q - 1)) dy dx`. -/
noncomputable def cohortP (p q : ℕ) (a b u : ℝ) : ℝ :=
  ∫ x in a..u, (min x b) ^ (p - 1) * ∫ y in x..u, ((min y b) ^ (q - 1) - (min x b) ^ (q - 1))

private lemma cohort_integrable_min_pow (m : ℕ) (b c d : ℝ) :
    IntervalIntegrable (fun y : ℝ => (min y b) ^ m) volume c d :=
  ((continuous_id.min continuous_const).pow m).intervalIntegrable c d

private lemma cohort_inner_continuous (m : ℕ) (b u : ℝ) :
    Continuous (fun x : ℝ => ∫ y in x..u, (min y b) ^ m) := by
  have hcont : Continuous (fun y : ℝ => (min y b) ^ m) :=
    (continuous_id.min continuous_const).pow m
  have hprim : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..x, (min y b) ^ m) :=
    intervalIntegral.continuous_primitive (μ := (volume : Measure ℝ))
      (fun a' b' => hcont.intervalIntegrable (μ := (volume : Measure ℝ)) a' b') 0
  have heq : (fun x : ℝ => ∫ y in x..u, (min y b) ^ m) =
      fun x => (∫ y in (0 : ℝ)..u, (min y b) ^ m) - (∫ y in (0 : ℝ)..x, (min y b) ^ m) := by
    ext x
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := (volume : Measure ℝ)) 0 x)
      (hcont.intervalIntegrable (μ := (volume : Measure ℝ)) x u)
    linarith
  rw [heq]
  exact continuous_const.sub hprim

private lemma cohortK_nonneg (p q : ℕ) {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ u) :
    0 ≤ cohortK p q a b u := by
  unfold cohortK
  refine intervalIntegral.integral_nonneg hau fun x hx => ?_
  have hminx : 0 ≤ min x b := le_min (ha.trans hx.1) hb
  refine mul_nonneg (pow_nonneg hminx _) ?_
  refine intervalIntegral.integral_nonneg hx.2 fun y hy => ?_
  exact pow_nonneg (le_min (ha.trans (hx.1.trans hy.1)) hb) _

private lemma cohortP_eq_sub {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (a b u : ℝ) :
    cohortP p q a b u = cohortK p q a b u - cohortD p q a b u := by
  unfold cohortP cohortK cohortD
  have hadd : p - 1 + (q - 1) = p + q - 2 := by omega
  have hsub : ∀ x : ℝ,
      (min x b) ^ (p - 1) * ∫ y in x..u, ((min y b) ^ (q - 1) - (min x b) ^ (q - 1)) =
      (min x b) ^ (p - 1) * (∫ y in x..u, (min y b) ^ (q - 1)) -
      (min x b) ^ (p + q - 2) * (u - x) := by
    intro x
    rw [intervalIntegral.integral_sub (cohort_integrable_min_pow (q - 1) b x u)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_sub]
    congr 1
    rw [← hadd, pow_add]; ring
  rw [intervalIntegral.integral_congr (fun x _ => hsub x)]
  refine intervalIntegral.integral_sub ?_ ?_
  · exact (((continuous_id.min continuous_const).pow (p - 1)).mul
      (cohort_inner_continuous (q - 1) b u)).intervalIntegrable a u
  · exact (((continuous_id.min continuous_const).pow (p + q - 2)).mul
      (continuous_const.sub continuous_id)).intervalIntegrable a u

/-- Pointwise stochastic-order bound: if `1 ≤ p ≤ q`, then `cohortK q p ≤ cohortK p q`. -/
theorem cohortK_symm_le {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) {a b u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ u) :
    cohortK q p a b u ≤ cohortK p q a b u := by
  unfold cohortK
  have hint : ∀ r s : ℕ,
      IntervalIntegrable (fun x : ℝ => (min x b) ^ r * ∫ y in x..u, (min y b) ^ s) volume a u :=
    fun r s => (((continuous_id.min continuous_const).pow r).mul
      (cohort_inner_continuous s b u)).intervalIntegrable a u
  refine intervalIntegral.integral_mono_on hau (hint (q - 1) (p - 1)) (hint (p - 1) (q - 1)) ?_
  intro x hx
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hx.2
    ((cohort_integrable_min_pow (p - 1) b x u).const_mul _)
    ((cohort_integrable_min_pow (q - 1) b x u).const_mul _) ?_
  intro y hy
  have hmx : 0 ≤ min x b := le_min (ha.trans hx.1) hb
  have hxy : min x b ≤ min y b := min_le_min_right b hy.1
  have hpow : (min x b) ^ (q - p) ≤ (min y b) ^ (q - p) :=
    pow_le_pow_left₀ hmx hxy (q - p)
  have hadd : p - 1 + (q - p) = q - 1 := by omega
  have hl : (min x b) ^ (q - 1) * (min y b) ^ (p - 1) =
      (min x b) ^ (p - 1) * (min y b) ^ (p - 1) * (min x b) ^ (q - p) := by
    rw [← hadd, pow_add]; ring
  have hr : (min x b) ^ (p - 1) * (min y b) ^ (q - 1) =
      (min x b) ^ (p - 1) * (min y b) ^ (p - 1) * (min y b) ^ (q - p) := by
    rw [← hadd, pow_add]; ring
  rw [hl, hr]
  exact mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (pow_nonneg hmx _) (pow_nonneg (hmx.trans hxy) _))

private lemma poly_sum_ratio_nonneg {p q : ℕ} (hpq : p ≤ q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ (p : ℝ) * t ^ p - (q : ℝ) * t ^ q + ((q : ℝ) - (p : ℝ)) * t ^ (p + q) := by
  have h1 : (p : ℝ) * t ^ p * (1 - t ^ (q - p)) =
      (1 - t) * ((p : ℝ) * ∑ k ∈ Finset.range (q - p), t ^ (p + k)) := by
    have hgeom := geom_sum_mul_neg t (q - p)
    have hsum : ∑ k ∈ Finset.range (q - p), t ^ (p + k) =
        t ^ p * ∑ k ∈ Finset.range (q - p), t ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]
    rw [hsum]
    have hsub : 1 - t ^ (q - p) = (1 - t) * ∑ k ∈ Finset.range (q - p), t ^ k := by linarith
    rw [hsub]; ring
  have h2 : ((q : ℝ) - (p : ℝ)) * t ^ q * (1 - t ^ p) =
      (1 - t) * (((q : ℝ) - (p : ℝ)) * ∑ j ∈ Finset.range p, t ^ (q + j)) := by
    have hgeom := geom_sum_mul_neg t p
    have hsum : ∑ j ∈ Finset.range p, t ^ (q + j) =
        t ^ q * ∑ j ∈ Finset.range p, t ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
    rw [hsum]
    have hsub : 1 - t ^ p = (1 - t) * ∑ j ∈ Finset.range p, t ^ j := by linarith
    rw [hsub]; ring
  have hadd : p + (q - p) = q := Nat.add_sub_of_le hpq
  have hlhs : (p : ℝ) * t ^ p - (q : ℝ) * t ^ q + ((q : ℝ) - (p : ℝ)) * t ^ (p + q) =
      (p : ℝ) * t ^ p * (1 - t ^ (q - p)) - ((q : ℝ) - (p : ℝ)) * t ^ q * (1 - t ^ p) := by
    have hpow1 : t ^ p * t ^ (q - p) = t ^ q := by rw [← pow_add, hadd]
    have hpow2 : t ^ q * t ^ p = t ^ (p + q) := by rw [← pow_add, add_comm]
    linear_combination (p : ℝ) * hpow1 - ((q : ℝ) - (p : ℝ)) * hpow2
  rw [hlhs, h1, h2, ← mul_sub]
  refine mul_nonneg (by linarith) ?_
  have hA : ((q - p : ℕ) : ℝ) * t ^ q ≤ ∑ k ∈ Finset.range (q - p), t ^ (p + k) := by
    have hconst : ((q - p : ℕ) : ℝ) * t ^ q = ∑ _k ∈ Finset.range (q - p), t ^ q := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun k hk => ?_
    have hklt : p + k ≤ q := by have := Finset.mem_range.1 hk; omega
    exact pow_le_pow_of_le_one ht0 ht1 hklt
  have hB : ∑ j ∈ Finset.range p, t ^ (q + j) ≤ (p : ℝ) * t ^ q := by
    have hconst : (p : ℝ) * t ^ q = ∑ _j ∈ Finset.range p, t ^ q := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun j _ => pow_le_pow_of_le_one ht0 ht1 (Nat.le_add_right q j)
  have hqp : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hpq
  rw [hqp] at hA
  have hqp_nn : 0 ≤ (q : ℝ) - (p : ℝ) :=
    sub_nonneg.2 (show (p : ℝ) ≤ (q : ℝ) by exact_mod_cast hpq)
  nlinarith

private lemma poly_sum_pin_nonneg (c : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ 1 - ((c : ℝ) + 1) * t ^ c + (c : ℝ) * t ^ (c + 1) := by
  have hgeom := geom_sum_mul_neg t c
  have hid : 1 - ((c : ℝ) + 1) * t ^ c + (c : ℝ) * t ^ (c + 1) =
      (1 - t) * ∑ k ∈ Finset.range c, (t ^ k - t ^ c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsub : (1 - t) * ∑ k ∈ Finset.range c, t ^ k = 1 - t ^ c := by linarith
    rw [mul_sub, hsub, pow_succ]
    ring
  rw [hid]
  refine mul_nonneg (by linarith) (Finset.sum_nonneg fun k hk => ?_)
  have hkle : k ≤ c := (Finset.mem_range.1 hk).le
  linarith [pow_le_pow_of_le_one ht0 ht1 hkle]

private lemma cohortK_eval_le_a {p q : ℕ} {a b u : ℝ} (hba : b ≤ a) (hau : a ≤ u) :
    cohortK p q a b u = b ^ (p - 1) * b ^ (q - 1) * (u - a) ^ 2 / 2 := by
  unfold cohortK
  have h1 : ∫ x in a..u, (min x b) ^ (p - 1) * ∫ y in x..u, (min y b) ^ (q - 1) =
      ∫ x in a..u, b ^ (p - 1) * (b ^ (q - 1) * (u - x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hau] at hx
    rw [min_eq_right (hba.trans hx.1)]
    congr 1
    have h2 : ∫ y in x..u, (min y b) ^ (q - 1) = ∫ _y in x..u, b ^ (q - 1) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hx.2] at hy
      rw [min_eq_right (hba.trans (hx.1.trans hy.1))]
    rw [h2, intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [h1]
  have h2 : ∫ x in a..u, b ^ (p - 1) * (b ^ (q - 1) * (u - x)) =
      b ^ (p - 1) * b ^ (q - 1) * (∫ x in a..u, (u - x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  have hint_id : IntervalIntegrable (fun x : ℝ => x) volume a u :=
    continuous_id.intervalIntegrable a u
  have hid : ∫ x in a..u, x = (u ^ 2 - a ^ 2) / 2 := integral_id
  rw [h2, intervalIntegral.integral_sub intervalIntegrable_const hint_id,
    intervalIntegral.integral_const, smul_eq_mul, hid]
  ring

private lemma cohortD_eval_le_a {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {a b u : ℝ} (hba : b ≤ a) (hau : a ≤ u) :
    cohortD p q a b u = b ^ (p - 1) * b ^ (q - 1) * (u - a) ^ 2 / 2 := by
  unfold cohortD
  have hadd : p - 1 + (q - 1) = p + q - 2 := by omega
  have h1 : ∫ x in a..u, (min x b) ^ (p + q - 2) * (u - x) =
      b ^ (p + q - 2) * (∫ x in a..u, (u - x)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hau] at hx
    rw [min_eq_right (hba.trans hx.1)]
  have hint_id : IntervalIntegrable (fun x : ℝ => x) volume a u :=
    continuous_id.intervalIntegrable a u
  have hid : ∫ x in a..u, x = (u ^ 2 - a ^ 2) / 2 := integral_id
  rw [h1, intervalIntegral.integral_sub intervalIntegrable_const hint_id,
    intervalIntegral.integral_const, smul_eq_mul, hid, ← hadd, pow_add]
  ring

private lemma cohortK_eval_lt_b {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a b u : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbu : b ≤ u) :
    cohortK p q a b u =
      b ^ (p + q) * ((q : ℝ) - ((p : ℝ) + (q : ℝ)) * (a / b) ^ p +
        (p : ℝ) * (a / b) ^ (p + q)) / ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ))) +
      b ^ (p + q - 1) * (u - b) * (1 - (a / b) ^ p) / (p : ℝ) +
      b ^ (p + q - 2) * (u - b) ^ 2 / 2 := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
  have hcont : Continuous (fun x : ℝ => (min x b) ^ (p - 1) * ∫ y in x..u, (min y b) ^ (q - 1)) :=
    ((continuous_id.min continuous_const).pow (p - 1)).mul (cohort_inner_continuous (q - 1) b u)
  unfold cohortK
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b u)]
  have hUU : ∫ x in b..u, (min x b) ^ (p - 1) * ∫ y in x..u, (min y b) ^ (q - 1) =
      b ^ (p + q - 2) * (u - b) ^ 2 / 2 := by
    have h := cohortK_eval_le_a (p := p) (q := q) le_rfl hbu
    unfold cohortK at h
    have hadd : p - 1 + (q - 1) = p + q - 2 := by omega
    rw [h, ← pow_add, hadd]
  have hAB : ∫ x in a..b, (min x b) ^ (p - 1) * ∫ y in x..u, (min y b) ^ (q - 1) =
      b ^ (p + q) * ((q : ℝ) - ((p : ℝ) + (q : ℝ)) * (a / b) ^ p +
        (p : ℝ) * (a / b) ^ (p + q)) / ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ))) +
      b ^ (p + q - 1) * (u - b) * (1 - (a / b) ^ p) / (p : ℝ) := by
    have hcongr : ∫ x in a..b, (min x b) ^ (p - 1) * ∫ y in x..u, (min y b) ^ (q - 1) =
        ∫ x in a..b, ((b ^ q / (q : ℝ) + b ^ (q - 1) * (u - b)) * x ^ (p - 1) -
          (1 / (q : ℝ)) * x ^ (p + q - 1)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab.le] at hx
      rw [min_eq_left hx.2]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (cohort_integrable_min_pow (q - 1) b x b) (cohort_integrable_min_pow (q - 1) b b u)]
      have h1 : ∫ y in x..b, (min y b) ^ (q - 1) = (b ^ q - x ^ q) / (q : ℝ) := by
        have hc : ∫ y in x..b, (min y b) ^ (q - 1) = ∫ y in x..b, y ^ (q - 1) := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le hx.2] at hy
          rw [min_eq_left hy.2]
        rw [hc, integral_pow]
        have hq1 : q - 1 + 1 = q := by omega
        have hq1R : ((q - 1 : ℕ) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hq1
        rw [hq1, hq1R]
      have h2 : ∫ y in b..u, (min y b) ^ (q - 1) = b ^ (q - 1) * (u - b) := by
        have hc : ∫ y in b..u, (min y b) ^ (q - 1) = ∫ _y in b..u, b ^ (q - 1) := by
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [Set.uIcc_of_le hbu] at hy
          rw [min_eq_right hy.1]
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h1, h2]
      have hxp : x ^ (p - 1) * x ^ q = x ^ (p + q - 1) := by
        rw [← pow_add]; congr 1; omega
      field_simp [hq_pos.ne']
      linear_combination -hxp
    rw [hcongr, intervalIntegral.integral_sub
      (((continuous_pow (p - 1)).const_mul _).intervalIntegrable a b)
      (((continuous_pow (p + q - 1)).const_mul _).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    have hp1 : p - 1 + 1 = p := by omega
    have hp1R : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hp1
    have hpq1 : p + q - 1 + 1 = p + q := by omega
    have hpq1R : ((p + q - 1 : ℕ) : ℝ) + 1 = (p : ℝ) + (q : ℝ) := by
      have : ((p + q - 1 + 1 : ℕ) : ℝ) = ((p + q : ℕ) : ℝ) := by rw [hpq1]
      push_cast at this ⊢; linarith
    rw [hp1, hp1R, hpq1, hpq1R]
    have hb_pq1 : b ^ (q - 1) * b ^ p = b ^ (p + q - 1) := by
      rw [← pow_add]; congr 1; omega
    have ha_div_p : a ^ p = b ^ p * (a / b) ^ p := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero p hb_pos.ne')]
    have ha_div_pq : a ^ (p + q) = b ^ (p + q) * (a / b) ^ (p + q) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero (p + q) hb_pos.ne')]
    have hb_pq : b ^ q * b ^ p = b ^ (p + q) := by rw [← pow_add, add_comm]
    rw [ha_div_p, ha_div_pq]
    have hq_sub : b ^ (q - 1) * (b ^ p - b ^ p * (a / b) ^ p) =
        b ^ (p + q - 1) * (1 - (a / b) ^ p) := by
      calc b ^ (q - 1) * (b ^ p - b ^ p * (a / b) ^ p)
          = (b ^ (q - 1) * b ^ p) * (1 - (a / b) ^ p) := by ring
        _ = b ^ (p + q - 1) * (1 - (a / b) ^ p) := by rw [hb_pq1]
    field_simp [hp_pos.ne', hq_pos.ne', hpq_pos.ne']
    have hmul : b ^ q * b ^ p = b ^ (p + q) := hb_pq
    have hmul2 : b ^ (q - 1) * b ^ p = b ^ (p + q - 1) := hb_pq1
    linear_combination
      ((p : ℝ) + (q : ℝ)) * (1 - (a / b) ^ p) * hmul +
      (q : ℝ) * ((p : ℝ) + (q : ℝ)) * (u - b) * (1 - (a / b) ^ p) * hmul2
  rw [hAB, hUU]

private lemma cohortD_eval_lt_b {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a b u : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbu : b ≤ u) :
    cohortD p q a b u =
      b ^ (p + q) * (1 - ((p : ℝ) + (q : ℝ)) * (a / b) ^ (p + q - 1) +
        ((p : ℝ) + (q : ℝ) - 1) * (a / b) ^ (p + q)) /
          (((p : ℝ) + (q : ℝ) - 1) * ((p : ℝ) + (q : ℝ))) +
      b ^ (p + q - 1) * (u - b) * (1 - (a / b) ^ (p + q - 1)) / ((p : ℝ) + (q : ℝ) - 1) +
      b ^ (p + q - 2) * (u - b) ^ 2 / 2 := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  let m : ℕ := p + q - 1
  have hm_ge : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_ge
  have hmR : (m : ℝ) = (p : ℝ) + (q : ℝ) - 1 := by
    have : m + 1 = p + q := by omega
    have hcast : ((m + 1 : ℕ) : ℝ) = ((p + q : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hcont : Continuous (fun x : ℝ => (min x b) ^ (p + q - 2) * (u - x)) :=
    ((continuous_id.min continuous_const).pow (p + q - 2)).mul
      (continuous_const.sub continuous_id)
  unfold cohortD
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b u)]
  have hUU : ∫ x in b..u, (min x b) ^ (p + q - 2) * (u - x) =
      b ^ (p + q - 2) * (u - b) ^ 2 / 2 := by
    have h := cohortD_eval_le_a hp hq le_rfl hbu
    unfold cohortD at h
    have hadd : p - 1 + (q - 1) = p + q - 2 := by omega
    rw [h, ← pow_add, hadd]
  have hAB : ∫ x in a..b, (min x b) ^ (p + q - 2) * (u - x) =
      b ^ (p + q) * (1 - ((p : ℝ) + (q : ℝ)) * (a / b) ^ (p + q - 1) +
        ((p : ℝ) + (q : ℝ) - 1) * (a / b) ^ (p + q)) /
          (((p : ℝ) + (q : ℝ) - 1) * ((p : ℝ) + (q : ℝ))) +
      b ^ (p + q - 1) * (u - b) * (1 - (a / b) ^ (p + q - 1)) / ((p : ℝ) + (q : ℝ) - 1) := by
    have hcongr : ∫ x in a..b, (min x b) ^ (p + q - 2) * (u - x) =
        ∫ x in a..b, (u * x ^ (m - 1) - x ^ m) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab.le] at hx
      rw [min_eq_left hx.2]
      have hm1 : p + q - 2 = m - 1 := by omega
      have hpow : x ^ (m - 1) * x = x ^ m := by
        rw [← pow_succ]; congr 1; omega
      rw [hm1]; linear_combination -hpow
    rw [hcongr, intervalIntegral.integral_sub
      (((continuous_pow (m - 1)).const_mul u).intervalIntegrable a b)
      ((continuous_pow m).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    have hm1 : m - 1 + 1 = m := by omega
    have hm1R : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
    have hmsucc : m + 1 = p + q := by omega
    rw [hm1, hm1R, hmsucc]
    have ha_m : a ^ m = b ^ m * (a / b) ^ m := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hb_pos.ne')]
    have ha_pq : a ^ (p + q) = b ^ (p + q) * (a / b) ^ (p + q) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero (p + q) hb_pos.ne')]
    have hb_succ : b * b ^ m = b ^ (p + q) := by
      rw [← pow_succ', hmsucc]
    rw [ha_m, ha_pq]
    have hpqR : (p : ℝ) + (q : ℝ) = (m : ℝ) + 1 := by linarith
    have hm_sub : (p : ℝ) + (q : ℝ) - 1 = (m : ℝ) := by linarith
    change u * ((b ^ m - b ^ m * (a / b) ^ m) / (m : ℝ)) -
        (b ^ (p + q) - b ^ (p + q) * (a / b) ^ (p + q)) / ((m : ℝ) + 1) =
      b ^ (p + q) * (1 - ((p : ℝ) + (q : ℝ)) * (a / b) ^ m +
        ((p : ℝ) + (q : ℝ) - 1) * (a / b) ^ (p + q)) /
          (((p : ℝ) + (q : ℝ) - 1) * ((p : ℝ) + (q : ℝ))) +
      b ^ m * (u - b) * (1 - (a / b) ^ m) / ((p : ℝ) + (q : ℝ) - 1)
    rw [hm_sub, hpqR, ← hb_succ]
    field_simp [hm_pos.ne', hm1_pos.ne']
    ring
  rw [hAB, hUU]

/-- Pointwise comparison upper bound: for `1 ≤ p ≤ q`, `0 ≤ a ≤ u`, and `0 ≤ b ≤ u`,
`p * cohortK p q a b u ≤ q * cohortK q p a b u`. -/
theorem cohortK_ratio_le {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) {a b u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ u) (hbu : b ≤ u) :
    (p : ℝ) * cohortK p q a b u ≤ (q : ℝ) * cohortK q p a b u := by
  have hq : 1 ≤ q := le_trans hp hpq
  by_cases hba : b ≤ a
  · rw [cohortK_eval_le_a hba hau, cohortK_eval_le_a hba hau]
    have hnn : 0 ≤ b ^ (p - 1) * b ^ (q - 1) * (u - a) ^ 2 / 2 := by positivity
    have hpqR : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
    have hcomm : b ^ (q - 1) * b ^ (p - 1) = b ^ (p - 1) * b ^ (q - 1) := mul_comm _ _
    rw [hcomm]
    exact mul_le_mul_of_nonneg_right hpqR hnn
  · push Not at hba
    have hb_pos : 0 < b := lt_of_le_of_lt ha hba
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
    have ht0 : 0 ≤ a / b := div_nonneg ha hb_pos.le
    have ht1 : a / b ≤ 1 := (div_le_one hb_pos).2 hba.le
    rw [cohortK_eval_lt_b hp hq ha hba hbu, cohortK_eval_lt_b hq hp ha hba hbu]
    have h1 : (p : ℝ) * (b ^ (p + q) * ((q : ℝ) - ((p : ℝ) + (q : ℝ)) * (a / b) ^ p +
          (p : ℝ) * (a / b) ^ (p + q)) / ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)))) ≤
        (q : ℝ) * (b ^ (q + p) * ((p : ℝ) - ((q : ℝ) + (p : ℝ)) * (a / b) ^ q +
          (q : ℝ) * (a / b) ^ (q + p)) / ((q : ℝ) * (p : ℝ) * ((q : ℝ) + (p : ℝ)))) := by
      have hpoly := poly_sum_ratio_nonneg hpq ht0 ht1
      have hcomm : q + p = p + q := add_comm q p
      rw [hcomm]
      have hden : 0 < (p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)) := by positivity
      have hdiff : (q : ℝ) * (b ^ (p + q) * ((p : ℝ) - ((q : ℝ) + (p : ℝ)) * (a / b) ^ q +
            (q : ℝ) * (a / b) ^ (p + q)) / ((q : ℝ) * (p : ℝ) * ((q : ℝ) + (p : ℝ)))) -
          (p : ℝ) * (b ^ (p + q) * ((q : ℝ) - ((p : ℝ) + (q : ℝ)) * (a / b) ^ p +
            (p : ℝ) * (a / b) ^ (p + q)) / ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)))) =
          b ^ (p + q) * ((p : ℝ) * (a / b) ^ p - (q : ℝ) * (a / b) ^ q +
            ((q : ℝ) - (p : ℝ)) * (a / b) ^ (p + q)) / ((p : ℝ) * (q : ℝ)) := by
        field_simp [hp_pos.ne', hq_pos.ne', hpq_pos.ne']
        ring
      have hnn : 0 ≤ b ^ (p + q) * ((p : ℝ) * (a / b) ^ p - (q : ℝ) * (a / b) ^ q +
            ((q : ℝ) - (p : ℝ)) * (a / b) ^ (p + q)) / ((p : ℝ) * (q : ℝ)) :=
        div_nonneg (mul_nonneg (pow_nonneg hb_pos.le _) hpoly) (by positivity)
      linarith
    have h2 : (p : ℝ) * (b ^ (p + q - 1) * (u - b) * (1 - (a / b) ^ p) / (p : ℝ)) ≤
        (q : ℝ) * (b ^ (q + p - 1) * (u - b) * (1 - (a / b) ^ q) / (q : ℝ)) := by
      rw [mul_div_cancel₀ _ hp_pos.ne', mul_div_cancel₀ _ hq_pos.ne', add_comm q p]
      have hpow : (a / b) ^ q ≤ (a / b) ^ p := pow_le_pow_of_le_one ht0 ht1 hpq
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (pow_nonneg hb_pos.le _) (by linarith))
    have h3 : (p : ℝ) * (b ^ (p + q - 2) * (u - b) ^ 2 / 2) ≤
        (q : ℝ) * (b ^ (q + p - 2) * (u - b) ^ 2 / 2) := by
      rw [add_comm q p]
      have hpqR : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
      exact mul_le_mul_of_nonneg_right hpqR (by positivity)
    linarith

/-- Pointwise pin-to-comparison bound: for `1 ≤ p`, `1 ≤ q`, `0 ≤ a ≤ u`, and `0 ≤ b ≤ u`,
`(p + q - 1) * cohortP p q a b u ≤ (q - 1) * cohortK p q a b u`. -/
theorem cohortP_ratio_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {a b u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ u) (hbu : b ≤ u) :
    ((p + q - 1 : ℕ) : ℝ) * cohortP p q a b u ≤
      ((q - 1 : ℕ) : ℝ) * cohortK p q a b u := by
  have hcast1 : ((p + q - 1 : ℕ) : ℝ) = (p : ℝ) + ((q - 1 : ℕ) : ℝ) := by
    have : p + q - 1 = p + (q - 1) := by omega
    rw [this]; push_cast; rfl
  rw [cohortP_eq_sub hp hq, hcast1]
  suffices h : (p : ℝ) * cohortK p q a b u ≤
      ((p : ℝ) + ((q - 1 : ℕ) : ℝ)) * cohortD p q a b u by linarith
  let c : ℕ := q - 1
  have hq_eq : q = c + 1 := by omega
  have hqR : (q : ℝ) = (c : ℝ) + 1 := by exact_mod_cast hq_eq
  by_cases hba : b ≤ a
  · rw [cohortK_eval_le_a hba hau, cohortD_eval_le_a hp hq hba hau]
    have hnn : 0 ≤ b ^ (p - 1) * b ^ (q - 1) * (u - a) ^ 2 / 2 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) c]) hnn
  · push Not at hba
    have hb_pos : 0 < b := lt_of_le_of_lt ha hba
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hpq_pos : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by linarith
    have hpc_pos : (0 : ℝ) < (p : ℝ) + (c : ℝ) := by positivity
    have hpc_eq : (p : ℝ) + (q : ℝ) - 1 = (p : ℝ) + (c : ℝ) := by linarith
    have ht0 : 0 ≤ a / b := div_nonneg ha hb_pos.le
    have ht1 : a / b ≤ 1 := (div_le_one hb_pos).2 hba.le
    rw [cohortK_eval_lt_b hp hq ha hba hbu, cohortD_eval_lt_b hp hq ha hba hbu]
    have h1 : (p : ℝ) * (b ^ (p + q) * ((q : ℝ) - ((p : ℝ) + (q : ℝ)) * (a / b) ^ p +
          (p : ℝ) * (a / b) ^ (p + q)) / ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)))) ≤
        ((p : ℝ) + (c : ℝ)) * (b ^ (p + q) * (1 - ((p : ℝ) + (q : ℝ)) * (a / b) ^ (p + q - 1) +
          ((p : ℝ) + (q : ℝ) - 1) * (a / b) ^ (p + q)) /
          (((p : ℝ) + (q : ℝ) - 1) * ((p : ℝ) + (q : ℝ)))) := by
      have hpoly := poly_sum_pin_nonneg c ht0 ht1
      have hpow_pc : (a / b) ^ (p + q - 1) = (a / b) ^ p * (a / b) ^ c := by
        rw [← pow_add]; congr 1; omega
      have hpow_pq : (a / b) ^ (p + q) = (a / b) ^ p * (a / b) ^ (c + 1) := by
        rw [← pow_add]; congr 1; omega
      have hdiff : ((p : ℝ) + (c : ℝ)) * (b ^ (p + q) * (1 - ((p : ℝ) + (q : ℝ)) *
            (a / b) ^ (p + q - 1) + ((p : ℝ) + (q : ℝ) - 1) * (a / b) ^ (p + q)) /
            (((p : ℝ) + (q : ℝ) - 1) * ((p : ℝ) + (q : ℝ)))) -
          (p : ℝ) * (b ^ (p + q) * ((q : ℝ) - ((p : ℝ) + (q : ℝ)) * (a / b) ^ p +
            (p : ℝ) * (a / b) ^ (p + q)) / ((p : ℝ) * (q : ℝ) * ((p : ℝ) + (q : ℝ)))) =
          b ^ (p + q) * (a / b) ^ p * (1 - ((c : ℝ) + 1) * (a / b) ^ c +
            (c : ℝ) * (a / b) ^ (c + 1)) / (q : ℝ) := by
        rw [hpc_eq, hpow_pc, hpow_pq, hqR]
        have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
        have hpc1_pos : (0 : ℝ) < (p : ℝ) + ((c : ℝ) + 1) := by positivity
        field_simp [hp_pos.ne', hc1_pos.ne', hpc_pos.ne', hpc1_pos.ne']
        ring
      have hnn : 0 ≤ b ^ (p + q) * (a / b) ^ p * (1 - ((c : ℝ) + 1) * (a / b) ^ c +
            (c : ℝ) * (a / b) ^ (c + 1)) / (q : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hb_pos.le _) (pow_nonneg ht0 _)) hpoly)
          hq_pos.le
      linarith
    have h2 : (p : ℝ) * (b ^ (p + q - 1) * (u - b) * (1 - (a / b) ^ p) / (p : ℝ)) ≤
        ((p : ℝ) + (c : ℝ)) * (b ^ (p + q - 1) * (u - b) * (1 - (a / b) ^ (p + q - 1)) /
          ((p : ℝ) + (q : ℝ) - 1)) := by
      rw [hpc_eq, mul_div_cancel₀ _ hp_pos.ne', mul_div_cancel₀ _ hpc_pos.ne']
      have hpow : (a / b) ^ (p + q - 1) ≤ (a / b) ^ p :=
        pow_le_pow_of_le_one ht0 ht1 (by omega)
      exact mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (pow_nonneg hb_pos.le _) (by linarith))
    have h3 : (p : ℝ) * (b ^ (p + q - 2) * (u - b) ^ 2 / 2) ≤
        ((p : ℝ) + (c : ℝ)) * (b ^ (p + q - 2) * (u - b) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) c]) (by positivity)
    linarith

end PrivateCohortIntegrals

/-! ## Section 3: Private Cohorts with Arbitrary Common Gates (`pinProb ≤ 8 / 45`) -/

section PrivateCohortsCommonGate

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- The private lower cohort of `t ∈ T`: lower distinguishers lying below `t` and omitting the
other two elements of `T`. -/
noncomputable def privateCohort (T : Finset α) (t : α) : Finset α :=
  (lowerDist T).filter fun d => omissionSet T d = T.erase t

/-- All private lower distinguishers (those omitting 2 elements of `T`). -/
noncomputable def allPrivate (T : Finset α) : Finset α :=
  (lowerDist T).filter fun d => (omissionSet T d).card = 2

/-- **Private-cohort common-gate condition** (`balance-mixed-high-M-and-private-cohorts.md` §2):
`T` is a 3-element designated antichain whose distinguishing lower outsiders have size-2 omission
types (private cohorts), and every remaining element outside `T ∪ allPrivate T` is uniform in its
order relation to `T` and separately uniform in its order relation to `allPrivate T`. -/
def HasPrivateCohortsCommonGate (T : Finset α) : Prop :=
  IsDesignatedAntichain T ∧ T.card = 3 ∧
  (∀ d ∈ lowerDist T, omissionSet T d = ∅ ∨ (omissionSet T d).card = 2) ∧
  (∀ z, z ∉ T ∪ allPrivate T →
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, (z < t₁ ↔ z < t₂) ∧ (t₁ < z ↔ t₂ < z)) ∧
    (∀ d₁ ∈ allPrivate T, ∀ d₂ ∈ allPrivate T, (z < d₁ ↔ z < d₂) ∧ (d₁ < z ↔ d₂ < z)))

/-- `HasPrivateCohortsCommonGate T` implies `IsUnilateralTriple T`. -/
theorem HasPrivateCohortsCommonGate.isUnilateralTriple {T : Finset α}
    (hP : HasPrivateCohortsCommonGate T) : IsUnilateralTriple T := by
  rcases hP with ⟨hT, hcard, hlow, hunif⟩
  refine ⟨hT, hcard, fun d hd => ?_, fun u hu => ?_⟩
  · rcases hlow d hd with h0 | h2
    · simp [h0]
    · simp [h2]
  · have hu_not : u ∉ T ∪ allPrivate T := by
      rw [Finset.mem_union]; push Not
      refine ⟨(mem_upperDist.1 hu).1, fun hmem => ?_⟩
      exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT)
        (Finset.mem_filter.1 hmem).1 hu
    obtain ⟨_, t₀, ht₀, ht₀u⟩ := mem_upperDist.1 hu
    have hempty : omissionSet T u = ∅ := by
      ext t; simp only [mem_omissionSet, Finset.notMem_empty, iff_false, not_and]
      intro ht hi
      have htu : t < u := ((hunif u hu_not).1 t₀ ht₀ t ht).2.1 ht₀u
      exact hi.2 htu.le
    simp [hempty]

/-- Order-polytope probability equals linear-extension probability for any event agreeing on every
strict linear-extension chamber. -/
private lemma polyProb_eq_prob {Q : Type*} [PartialOrder Q] [Fintype Q]
    (E : LinExt Q → Prop) (S : Set (Q → ℝ)) (_hS : MeasurableSet S)
    (hagree : ∀ L : LinExt Q, ∀ v ∈ chainSet (fun x => (L.1 x : ℕ)) (Icc (0 : ℝ) 1),
      v ∈ S ↔ E L) :
    polyProb (Q := Q) S = prob E := by
  classical
  let _ : Fintype (LinExt Q) := Fintype.ofFinite (LinExt Q)
  let I : Set ℝ := Icc (0 : ℝ) 1
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hI_vol : volume I = 1 := by simp [I]
  let C (L : LinExt Q) : Set (Q → ℝ) := chainSet (fun x => (L.1 x : ℕ)) I
  have hC_meas : ∀ L : LinExt Q, MeasurableSet (C L) :=
    fun L => measurableSet_chainSet _ hI_meas
  have hC_sub : ∀ L : LinExt Q, C L ⊆ orderPolytope Q := fun L v hv =>
    ⟨fun x y hxy => (hv.1 x y (L.2 hxy)).le, hv.2⟩
  have hdisj : Pairwise (Function.onFun Disjoint (fun L : {L : LinExt Q // E L} => C L.1)) := by
    intro L₁ L₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro v hv₁ hv₂
    apply hne; apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; apply Fin.ext
    rw [val_eq_lowerCount L₁.1.1 (fun a b h => hv₁.1 a b h) x,
        val_eq_lowerCount L₂.1.1 (fun a b h => hv₂.1 a b h) x]
  have hsub : (⋃ L : {L : LinExt Q // E L}, C L.1) ⊆ orderPolytope Q ∩ S := by
    refine Set.iUnion_subset fun ⟨L, hEL⟩ v hv => ⟨hC_sub L hv, (hagree L v hv).2 hEL⟩
  have hcover : orderPolytope Q ∩ S ⊆
      (⋃ L : {L : LinExt Q // E L}, C L.1) ∪ {v : Q → ℝ | ¬ Function.Injective v} := by
    intro v ⟨hvO, hvS⟩
    by_cases hinj : Function.Injective v
    · left
      let e : Q ≃ Fin (Fintype.card Q) := lowerCountEquiv hinj
      have hmono : StrictMono e := fun x y hxy =>
        (lowerCountEquiv_lt_iff hinj).2 (lt_of_le_of_ne (hvO.1 x y hxy) (hinj.ne hxy.ne))
      let L : LinExt Q := ⟨e, hmono⟩
      have hvC : v ∈ C L := ⟨fun a b hab => (lowerCountEquiv_lt_iff hinj).1 hab, hvO.2⟩
      exact Set.mem_iUnion.2 ⟨⟨L, (hagree L v hvC).1 hvS⟩, hvC⟩
    · exact Or.inr hinj
  have hvol_eq : volume (orderPolytope Q ∩ S) = volume (⋃ L : {L : LinExt Q // E L}, C L.1) := by
    apply le_antisymm
    · calc volume (orderPolytope Q ∩ S)
          ≤ volume ((⋃ L : {L : LinExt Q // E L}, C L.1) ∪ {v : Q → ℝ | ¬ Function.Injective v}) :=
            measure_mono hcover
        _ ≤ volume (⋃ L : {L : LinExt Q // E L}, C L.1) +
            volume {v : Q → ℝ | ¬ Function.Injective v} := measure_union_le _ _
        _ = volume (⋃ L : {L : LinExt Q // E L}, C L.1) := by rw [volume_not_injective, add_zero]
    · exact measure_mono hsub
  have hU := measure_iUnion (μ := volume) hdisj (fun L => hC_meas L.1)
  rw [tsum_fintype] at hU
  have hC_vol : ∀ L : LinExt Q,
      volume (C L) = 1 / ((Fintype.card Q).factorial : ℝ≥0∞) := fun L => by
    have hinj : Function.Injective (fun x : Q => (L.1 x : ℕ)) :=
      fun a b h => L.1.injective (Fin.ext h)
    rw [volume_chainSet hinj hI_meas, hI_vol, one_pow]
  have hvol_S : volume (orderPolytope Q ∩ S) =
      (Nat.card {L : LinExt Q // E L} : ℝ≥0∞) / ((Fintype.card Q).factorial : ℝ≥0∞) := by
    rw [hvol_eq, hU, Finset.sum_congr rfl (fun L _ => hC_vol L.1), Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one_div]
  unfold polyProb prob
  rw [hvol_S, volume_orderPolytope, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hfac : ((Fintype.card Q).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (Fintype.card Q)).ne'
  rw [div_div_div_cancel_right₀ hfac]

/-- Scaled order polytope on `[F, M]` for a finite poset `P`. -/
def scaledOrderPolytope (P : Type*) [PartialOrder P] (F M : ℝ) : Set (P → ℝ) :=
  {y | (∀ u v : P, u < v → y u ≤ y v) ∧ ∀ u : P, y u ∈ Icc F M}

private lemma measurableSet_scaledOrderPolytope (P : Type*) [PartialOrder P] [Fintype P]
    (F M : ℝ) : MeasurableSet (scaledOrderPolytope P F M) := by
  have h1 : MeasurableSet {y : P → ℝ | ∀ u v : P, u < v → y u ≤ y v} := by
    have heq : {y : P → ℝ | ∀ u v : P, u < v → y u ≤ y v} =
        ⋂ u : P, ⋂ v : P, ⋂ (_ : u < v), {y : P → ℝ | y u ≤ y v} := by ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply u) (measurable_pi_apply v)
  have h2 : MeasurableSet {y : P → ℝ | ∀ u : P, y u ∈ Icc F M} := by
    have heq : {y : P → ℝ | ∀ u : P, y u ∈ Icc F M} =
        ⋂ u : P, (fun y : P → ℝ => y u) ⁻¹' Icc F M := by ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun u => (measurable_pi_apply u) measurableSet_Icc
  exact h1.inter h2

private lemma volume_scaledOrderPolytope (P : Type*) [PartialOrder P] [Fintype P]
    {F M : ℝ} (hFM : F ≤ M) :
    volume (scaledOrderPolytope P F M) =
      ENNReal.ofReal ((M - F) ^ Fintype.card P) * volume (orderPolytope P) := by
  let L : ℝ := M - F
  have hL : 0 ≤ L := sub_nonneg.2 hFM
  have heq : scaledOrderPolytope P F M =
      (fun y : P → ℝ => y + (fun _ => (-F))) ⁻¹' (L • orderPolytope P) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_smul_set, scaledOrderPolytope, orderPolytope,
      Set.mem_ofPred_eq]
    rcases eq_or_lt_of_le hFM with rfl | hlt
    · have hL0 : L = 0 := sub_self F
      rw [hL0]
      constructor
      · rintro ⟨_, hIcc⟩
        refine ⟨fun _ => 0, ⟨fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
        ext u
        have hu : y u = F := le_antisymm (hIcc u).2 (hIcc u).1
        simp [hu]
      · rintro ⟨w, _, hw⟩
        have hy : ∀ u, y u = F := fun u => by
          have := congrFun hw u
          simp only [Pi.smul_apply, smul_eq_mul, zero_mul, Pi.add_apply] at this
          linarith
        exact ⟨fun u v _ => by rw [hy u, hy v], fun u => by rw [hy u]; exact ⟨le_rfl, le_rfl⟩⟩
    · have hL_pos : 0 < L := sub_pos.2 hlt
      constructor
      · rintro ⟨hord, hIcc⟩
        refine ⟨fun u => (y u - F) / L, ⟨?_, ?_⟩, ?_⟩
        · intro u v huv
          exact div_le_div_of_nonneg_right (sub_le_sub_right (hord u v huv) F) hL_pos.le
        · intro u
          exact ⟨div_nonneg (sub_nonneg.2 (hIcc u).1) hL_pos.le,
            (div_le_one hL_pos).2 (by dsimp only [L]; linarith [(hIcc u).2])⟩
        · ext u; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
          field_simp [hL_pos.ne']; ring
      · rintro ⟨w, ⟨hord, h01⟩, hw⟩
        have hy : ∀ u, y u = F + L * w u := fun u => by
          have := congrFun hw u
          simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this
          linarith
        refine ⟨fun u v huv => ?_, fun u => ?_⟩
        · rw [hy u, hy v]
          linarith [mul_le_mul_of_nonneg_left (hord u v huv) hL_pos.le]
        · rw [hy u]
          refine ⟨by nlinarith [(h01 u).1], by dsimp only [L]; nlinarith [(h01 u).2]⟩
  rw [heq, measure_preimage_add_right, Measure.addHaar_smul, Module.finrank_pi,
    abs_of_nonneg (pow_nonneg hL _)]

private lemma volume_scaledOrderPolytope_diff (P : Type*) [PartialOrder P] [Fintype P]
    {F s M : ℝ} (hFs : F ≤ s) (hsM : s ≤ M) :
    volume {y ∈ scaledOrderPolytope P F M | ∃ u : P, s < y u} =
      ENNReal.ofReal ((M - F) ^ Fintype.card P - (s - F) ^ Fintype.card P) *
        volume (orderPolytope P) := by
  have hFM : F ≤ M := hFs.trans hsM
  have hset : {y ∈ scaledOrderPolytope P F M | ∃ u : P, s < y u} =
      scaledOrderPolytope P F M \ scaledOrderPolytope P F s := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, scaledOrderPolytope]
    constructor
    · rintro ⟨⟨hord, hIcc⟩, u, hu⟩
      exact ⟨⟨hord, hIcc⟩, fun ⟨_, hs⟩ => lt_irrefl _ (lt_of_lt_of_le hu (hs u).2)⟩
    · rintro ⟨⟨hord, hIcc⟩, hnot⟩
      refine ⟨⟨hord, hIcc⟩, ?_⟩
      by_contra hall; push Not at hall
      exact hnot ⟨hord, fun u => ⟨(hIcc u).1, hall u⟩⟩
  have hsub : scaledOrderPolytope P F s ⊆ scaledOrderPolytope P F M := fun y ⟨hord, hs⟩ =>
    ⟨hord, fun u => ⟨(hs u).1, (hs u).2.trans hsM⟩⟩
  have hfin : volume (scaledOrderPolytope P F s) ≠ ∞ := by
    rw [volume_scaledOrderPolytope P hFs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_orderPolytope_ne_top
  rw [hset, measure_sdiff hsub (measurableSet_scaledOrderPolytope P F s).nullMeasurableSet hfin,
    volume_scaledOrderPolytope P hFM, volume_scaledOrderPolytope P hFs, ← ENNReal.sub_mul
      (fun _ _ => volume_orderPolytope_ne_top)]
  congr 1
  have hle : (s - F) ^ Fintype.card P ≤ (M - F) ^ Fintype.card P :=
    pow_le_pow_left₀ (sub_nonneg.2 hFs) (sub_le_sub_right hsM F) _
  rw [ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.2 hFs) _)]

private lemma lintegral_Icc_Ioc_cohortK {p q : ℕ} (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    {F A B U : ℝ} (hFA : F ≤ A) (hFB : F ≤ B) (hAU : A ≤ U) :
    ∫⁻ x in Icc A U, ∫⁻ y in Ioc x U,
      ENNReal.ofReal ((min x B - F) ^ (p - 1) * (min y B - F) ^ (q - 1)) =
    ENNReal.ofReal (cohortK p q (A - F) (B - F) (U - F)) := by
  have hinner : ∀ x ∈ Icc A U,
      ∫⁻ y in Ioc x U, ENNReal.ofReal ((min x B - F) ^ (p - 1) * (min y B - F) ^ (q - 1)) =
      ENNReal.ofReal ((min (x - F) (B - F)) ^ (p - 1) *
        ∫ y in (x - F)..(U - F), (min y (B - F)) ^ (q - 1)) := by
    intro x hx
    have hmx_eq : min x B - F = min (x - F) (B - F) := (min_sub_sub_right x B F).symm
    have hmx_nn : 0 ≤ min (x - F) (B - F) :=
      le_min (sub_nonneg.2 (hFA.trans hx.1)) (sub_nonneg.2 hFB)
    have hprod : ∀ y : ℝ,
        ENNReal.ofReal ((min x B - F) ^ (p - 1) * (min y B - F) ^ (q - 1)) =
        ENNReal.ofReal ((min (x - F) (B - F)) ^ (p - 1)) *
          ENNReal.ofReal ((min (y - F) (B - F)) ^ (q - 1)) := fun y => by
      rw [hmx_eq, ← min_sub_sub_right y B F, ENNReal.ofReal_mul (pow_nonneg hmx_nn _)]
    simp_rw [hprod]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hnn_y : ∀ y ∈ Ioc x U, 0 ≤ (min (y - F) (B - F)) ^ (q - 1) := fun y hy =>
      pow_nonneg (le_min (sub_nonneg.2 (hFA.trans (hx.1.trans hy.1.le))) (sub_nonneg.2 hFB)) _
    have hint_y : IntegrableOn (fun y : ℝ => (min (y - F) (B - F)) ^ (q - 1)) (Ioc x U) volume :=
      ((((continuous_id.sub continuous_const).min continuous_const).pow
        _).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn_y),
      ← intervalIntegral.integral_of_le hx.2,
      intervalIntegral.integral_comp_sub_right (fun y => (min y (B - F)) ^ (q - 1)) F,
      ← ENNReal.ofReal_mul (pow_nonneg hmx_nn _)]
  rw [setLIntegral_congr_fun measurableSet_Icc hinner]
  have hcont_outer : Continuous (fun x : ℝ => (min (x - F) (B - F)) ^ (p - 1) *
      ∫ y in (x - F)..(U - F), (min y (B - F)) ^ (q - 1)) :=
    (((continuous_id.sub continuous_const).min continuous_const).pow (p - 1)).mul
      ((cohort_inner_continuous (q - 1) (B - F) (U - F)).comp (continuous_id.sub continuous_const))
  have hnn_outer : ∀ x ∈ Icc A U, 0 ≤ (min (x - F) (B - F)) ^ (p - 1) *
      ∫ y in (x - F)..(U - F), (min y (B - F)) ^ (q - 1) := fun x hx => by
    refine mul_nonneg (pow_nonneg (le_min (sub_nonneg.2 (hFA.trans hx.1)) (sub_nonneg.2 hFB)) _) ?_
    refine intervalIntegral.integral_nonneg (sub_le_sub_right hx.2 F) fun y hy => ?_
    exact pow_nonneg (le_min ((sub_nonneg.2 (hFA.trans hx.1)).trans hy.1) (sub_nonneg.2 hFB)) _
  rw [← ofReal_integral_eq_lintegral_ofReal hcont_outer.continuousOn.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc hnn_outer),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAU,
    intervalIntegral.integral_comp_sub_right
      (fun x => (min x (B - F)) ^ (p - 1) * ∫ y in x..(U - F), (min y (B - F)) ^ (q - 1)) F]
  rfl

private lemma lintegral_Icc_Ioc_cohortP {p q : ℕ} (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    {F A B U : ℝ} (hFA : F ≤ A) (hFB : F ≤ B) (hAU : A ≤ U) :
    ∫⁻ x in Icc A U, ∫⁻ y in Ioc x U,
      ENNReal.ofReal ((min x B - F) ^ (p - 1) *
        ((min y B - F) ^ (q - 1) - (min x B - F) ^ (q - 1))) =
    ENNReal.ofReal (cohortP p q (A - F) (B - F) (U - F)) := by
  have hinner : ∀ x ∈ Icc A U,
      ∫⁻ y in Ioc x U, ENNReal.ofReal ((min x B - F) ^ (p - 1) *
        ((min y B - F) ^ (q - 1) - (min x B - F) ^ (q - 1))) =
      ENNReal.ofReal ((min (x - F) (B - F)) ^ (p - 1) *
        ∫ y in (x - F)..(U - F),
          ((min y (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1))) := by
    intro x hx
    have hmx_eq : min x B - F = min (x - F) (B - F) := (min_sub_sub_right x B F).symm
    have hmx_nn : 0 ≤ min (x - F) (B - F) :=
      le_min (sub_nonneg.2 (hFA.trans hx.1)) (sub_nonneg.2 hFB)
    have hprod : ∀ y : ℝ,
        ENNReal.ofReal ((min x B - F) ^ (p - 1) *
          ((min y B - F) ^ (q - 1) - (min x B - F) ^ (q - 1))) =
        ENNReal.ofReal ((min (x - F) (B - F)) ^ (p - 1)) *
          ENNReal.ofReal ((min (y - F) (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1)) := by
      intro y; rw [hmx_eq, ← min_sub_sub_right y B F, ENNReal.ofReal_mul (pow_nonneg hmx_nn _)]
    simp_rw [hprod]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hnn_y : ∀ y ∈ Ioc x U,
        0 ≤ (min (y - F) (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1) := fun y hy => by
      have hle : min (x - F) (B - F) ≤ min (y - F) (B - F) :=
        min_le_min_right _ (sub_le_sub_right hy.1.le F)
      exact sub_nonneg.2 (pow_le_pow_left₀ hmx_nn hle _)
    have hint_y : IntegrableOn (fun y : ℝ =>
        (min (y - F) (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1)) (Ioc x U) volume :=
      ((((((continuous_id.sub continuous_const).min continuous_const).pow _).sub
        continuous_const).continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_y
      (ae_restrict_of_forall_mem measurableSet_Ioc hnn_y),
      ← intervalIntegral.integral_of_le hx.2,
      intervalIntegral.integral_comp_sub_right
        (fun y => (min y (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1)) F,
      ← ENNReal.ofReal_mul (pow_nonneg hmx_nn _)]
  rw [setLIntegral_congr_fun measurableSet_Icc hinner]
  have hcont_inner : Continuous (fun x : ℝ =>
      ∫ y in (x - F)..(U - F), ((min y (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1))) := by
    have heq : (fun x : ℝ => ∫ y in (x - F)..(U - F),
          ((min y (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1))) =
        fun x => (∫ y in (x - F)..(U - F), (min y (B - F)) ^ (q - 1)) -
          (min (x - F) (B - F)) ^ (q - 1) * ((U - F) - (x - F)) := by
      ext x
      rw [intervalIntegral.integral_sub (cohort_integrable_min_pow (q - 1) (B - F) (x - F) (U - F))
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [heq]
    exact ((cohort_inner_continuous (q - 1) (B - F) (U - F)).comp
        (continuous_id.sub continuous_const)).sub
      ((((continuous_id.sub continuous_const).min continuous_const).pow (q - 1)).mul
        (continuous_const.sub (continuous_id.sub continuous_const)))
  have hcont_outer : Continuous (fun x : ℝ => (min (x - F) (B - F)) ^ (p - 1) *
      ∫ y in (x - F)..(U - F), ((min y (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1))) :=
    (((continuous_id.sub continuous_const).min continuous_const).pow (p - 1)).mul hcont_inner
  have hnn_outer : ∀ x ∈ Icc A U, 0 ≤ (min (x - F) (B - F)) ^ (p - 1) *
      ∫ y in (x - F)..(U - F), ((min y (B - F)) ^ (q - 1) - (min (x - F) (B - F)) ^ (q - 1)) := by
    intro x hx
    have hmx_nn : 0 ≤ min (x - F) (B - F) :=
      le_min (sub_nonneg.2 (hFA.trans hx.1)) (sub_nonneg.2 hFB)
    refine mul_nonneg (pow_nonneg hmx_nn _) ?_
    refine intervalIntegral.integral_nonneg (sub_le_sub_right hx.2 F) fun y hy => ?_
    exact sub_nonneg.2 (pow_le_pow_left₀ hmx_nn (min_le_min_right _ hy.1) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hcont_outer.continuousOn.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc hnn_outer),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAU,
    intervalIntegral.integral_comp_sub_right
      (fun x => (min x (B - F)) ^ (p - 1) *
        ∫ y in x..(U - F), ((min y (B - F)) ^ (q - 1) - (min x (B - F)) ^ (q - 1))) F]
  rfl

private lemma fin3_exhaustive (i j k m : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    m = i ∨ m = j ∨ m = k := by
  revert i j k m; decide

private lemma measurableSet_scaled_slice {Ω P : Type*} [MeasurableSpace Ω]
    [PartialOrder P] [Fintype P] {px : Ω → ℝ} {py : Ω → P → ℝ}
    (hpx : Measurable px) (hpy : Measurable py) (F B : ℝ) :
    MeasurableSet {q : Ω | py q ∈ scaledOrderPolytope P F (min (px q) B)} := by
  have hord : MeasurableSet {q : Ω | ∀ u v : P, u < v → py q u ≤ py q v} := by
    have heq : {q : Ω | ∀ u v : P, u < v → py q u ≤ py q v} =
        ⋂ u : P, ⋂ v : P, ⋂ (_ : u < v), {q : Ω | py q u ≤ py q v} := by ext q; simp
    rw [heq]
    exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun v =>
      MeasurableSet.iInter fun _ =>
        measurableSet_le ((measurable_pi_apply u).comp hpy) ((measurable_pi_apply v).comp hpy)
  have hbd : MeasurableSet {q : Ω | ∀ u : P, F ≤ py q u ∧ py q u ≤ min (px q) B} := by
    have heq : {q : Ω | ∀ u : P, F ≤ py q u ∧ py q u ≤ min (px q) B} =
        ⋂ u : P, ({q : Ω | F ≤ py q u} ∩ {q : Ω | py q u ≤ min (px q) B}) := by ext q; simp
    rw [heq]
    exact MeasurableSet.iInter fun u =>
      (measurableSet_le measurable_const ((measurable_pi_apply u).comp hpy)).inter
      (measurableSet_le ((measurable_pi_apply u).comp hpy) (hpx.min measurable_const))
  exact hord.inter hbd

private abbrev pcZ (T : Finset α) := {w : α // w ∈ (T ∪ allPrivate T)ᶜ}

private abbrev pcD (T : Finset α) (σ : Fin 3 ≃ T) (m : Fin 3) :=
  {d : α // d ∈ privateCohort T (σ m).1}

private noncomputable def pcZ_A (T : Finset α) : Finset (pcZ T) := by
  classical exact Finset.univ.filter fun w => ∃ t ∈ T, w.1 < t

private noncomputable def pcZ_U (T : Finset α) : Finset (pcZ T) := by
  classical exact Finset.univ.filter fun w => ∃ t ∈ T, t < w.1

private noncomputable def pcZ_F (T : Finset α) : Finset (pcZ T) := by
  classical exact Finset.univ.filter fun w => ∃ d ∈ allPrivate T, w.1 < d

private noncomputable def pcZ_B (T : Finset α) : Finset (pcZ T) := by
  classical exact Finset.univ.filter fun w => ∃ d ∈ allPrivate T, d < w.1

private noncomputable def pcGateA (T : Finset α) (z : pcZ T → ℝ) : ℝ :=
  Finset.sup' (insert (0 : ℝ) ((pcZ_A T).image z)) (Finset.insert_nonempty _ _) id

private noncomputable def pcGateF (T : Finset α) (z : pcZ T → ℝ) : ℝ :=
  Finset.sup' (insert (0 : ℝ) ((pcZ_F T).image z)) (Finset.insert_nonempty _ _) id

private noncomputable def pcGateU (T : Finset α) (z : pcZ T → ℝ) : ℝ :=
  Finset.inf' (insert (1 : ℝ) ((pcZ_U T).image z)) (Finset.insert_nonempty _ _) id

private noncomputable def pcGateB (T : Finset α) (z : pcZ T → ℝ) : ℝ :=
  Finset.inf' (insert (1 : ℝ) ((pcZ_B T).image z)) (Finset.insert_nonempty _ _) id

private def pcGoodZ (T : Finset α) : Set (pcZ T → ℝ) :=
  {z ∈ orderPolytope (pcZ T) | pcGateA T z ≤ pcGateU T z ∧ pcGateF T z ≤ pcGateB T z}

private def pcBlockK (T : Finset α) (σ : Fin 3 ≃ T) (k : Fin 3) (z : pcZ T → ℝ) :
    Set (Option (pcD T σ k) → ℝ) :=
  {w | w none ∈ Icc (pcGateA T z) (pcGateU T z) ∧
    (fun d => w (some d)) ∈
      scaledOrderPolytope (pcD T σ k) (pcGateF T z) (min (w none) (pcGateB T z))}

private lemma pcGateA_le_iff (T : Finset α) (z : pcZ T → ℝ) (x : ℝ) :
    pcGateA T z ≤ x ↔ 0 ≤ x ∧ ∀ w ∈ pcZ_A T, z w ≤ x := by
  simp only [pcGateA, Finset.sup'_le_iff, Finset.mem_insert, Finset.mem_image, id_eq]
  constructor
  · intro h; exact ⟨h 0 (Or.inl rfl), fun w hw => h (z w) (Or.inr ⟨w, hw, rfl⟩)⟩
  · rintro ⟨h0, hw⟩ y (rfl | ⟨w, hwm, rfl⟩); exact h0; exact hw w hwm

private lemma pcGateF_le_iff (T : Finset α) (z : pcZ T → ℝ) (x : ℝ) :
    pcGateF T z ≤ x ↔ 0 ≤ x ∧ ∀ w ∈ pcZ_F T, z w ≤ x := by
  simp only [pcGateF, Finset.sup'_le_iff, Finset.mem_insert, Finset.mem_image, id_eq]
  constructor
  · intro h; exact ⟨h 0 (Or.inl rfl), fun w hw => h (z w) (Or.inr ⟨w, hw, rfl⟩)⟩
  · rintro ⟨h0, hw⟩ y (rfl | ⟨w, hwm, rfl⟩); exact h0; exact hw w hwm

private lemma le_pcGateU_iff (T : Finset α) (z : pcZ T → ℝ) (x : ℝ) :
    x ≤ pcGateU T z ↔ x ≤ 1 ∧ ∀ w ∈ pcZ_U T, x ≤ z w := by
  simp only [pcGateU, Finset.le_inf'_iff, Finset.mem_insert, Finset.mem_image, id_eq]
  constructor
  · intro h; exact ⟨h 1 (Or.inl rfl), fun w hw => h (z w) (Or.inr ⟨w, hw, rfl⟩)⟩
  · rintro ⟨h1, hw⟩ y (rfl | ⟨w, hwm, rfl⟩); exact h1; exact hw w hwm

private lemma le_pcGateB_iff (T : Finset α) (z : pcZ T → ℝ) (x : ℝ) :
    x ≤ pcGateB T z ↔ x ≤ 1 ∧ ∀ w ∈ pcZ_B T, x ≤ z w := by
  simp only [pcGateB, Finset.le_inf'_iff, Finset.mem_insert, Finset.mem_image, id_eq]
  constructor
  · intro h; exact ⟨h 1 (Or.inl rfl), fun w hw => h (z w) (Or.inr ⟨w, hw, rfl⟩)⟩
  · rintro ⟨h1, hw⟩ y (rfl | ⟨w, hwm, rfl⟩); exact h1; exact hw w hwm

private lemma pcGateF_le_pcGateA (T : Finset α) (z : pcZ T → ℝ) :
    pcGateF T z ≤ pcGateA T z := by
  classical
  refine (pcGateF_le_iff T z _).2 ⟨(pcGateA_le_iff T z _).1 le_rfl |>.1, fun w hw => ?_⟩
  have hwA : w ∈ pcZ_A T := by
    simp only [pcZ_F, pcZ_A, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨d, hd, hwd⟩ := hw
    obtain ⟨_, t, ht, hdt⟩ := mem_lowerDist.1 (Finset.mem_filter.1 hd).1
    exact ⟨t, ht, lt_trans hwd hdt⟩
  exact ((pcGateA_le_iff T z _).1 le_rfl).2 w hwA

private lemma pcGateB_le_pcGateU {T : Finset α} (hP : HasPrivateCohortsCommonGate T)
    (hpriv_ne : (allPrivate T).Nonempty) (z : pcZ T → ℝ) :
    pcGateB T z ≤ pcGateU T z := by
  classical
  refine (le_pcGateU_iff T z _).2 ⟨(le_pcGateB_iff T z _).1 le_rfl |>.1, fun w hw => ?_⟩
  have hwB : w ∈ pcZ_B T := by
    simp only [pcZ_U, pcZ_B, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    obtain ⟨t, ht, htw⟩ := hw
    obtain ⟨d₀, hd₀⟩ := hpriv_ne
    obtain ⟨_, t₀, ht₀, hd₀t₀⟩ := mem_lowerDist.1 (Finset.mem_filter.1 hd₀).1
    have hw_not : w.1 ∉ T ∪ allPrivate T := Finset.mem_compl.1 w.2
    have ht₀w : t₀ < w.1 := ((hP.2.2.2 w.1 hw_not).1 t ht t₀ ht₀).2.1 htw
    exact ⟨d₀, hd₀, lt_trans hd₀t₀ ht₀w⟩
  exact ((le_pcGateB_iff T z _).1 le_rfl).2 w hwB

private lemma measurableSet_pcGoodZ (T : Finset α) : MeasurableSet (pcGoodZ T) := by
  have hsup_ne : ∀ (s : Finset (pcZ T)) (hs : s.Nonempty),
      Continuous (fun z : pcZ T → ℝ => s.sup' hs z) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using continuous_apply a
    | cons a t ha ht ih =>
      have heq : (fun z : pcZ T → ℝ => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) z) =
          fun z => max (z a) (t.sup' ht z) := by
        ext z; exact Finset.sup'_cons ht z
      rw [heq]
      exact (continuous_apply a).max ih
  have hinf_ne : ∀ (s : Finset (pcZ T)) (hs : s.Nonempty),
      Continuous (fun z : pcZ T → ℝ => s.inf' hs z) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using continuous_apply a
    | cons a t ha ht ih =>
      have heq : (fun z : pcZ T → ℝ => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) z) =
          fun z => min (z a) (t.inf' ht z) := by
        ext z; exact Finset.inf'_cons ht z
      rw [heq]
      exact (continuous_apply a).min ih
  have hcont_sup : ∀ s : Finset (pcZ T),
      Continuous (fun z : pcZ T → ℝ =>
        Finset.sup' (insert (0 : ℝ) (s.image z)) (Finset.insert_nonempty _ _) id) := by
    intro s
    by_cases hs : s.Nonempty
    · have heq : (fun z : pcZ T → ℝ =>
            Finset.sup' (insert (0 : ℝ) (s.image z)) (Finset.insert_nonempty _ _) id) =
          fun z => max (0 : ℝ) (s.sup' hs z) := by
        ext z; rw [Finset.sup'_insert (hs.image z), Finset.sup'_image]; rfl
      rw [heq]
      exact continuous_const.max (hsup_ne s hs)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs]
      have heq : (fun z : pcZ T → ℝ =>
            Finset.sup' (insert (0 : ℝ) ((∅ : Finset (pcZ T)).image z))
              (Finset.insert_nonempty _ _) id) = fun _ => 0 := by ext z; simp
      rw [heq]; exact continuous_const
  have hcont_inf : ∀ s : Finset (pcZ T),
      Continuous (fun z : pcZ T → ℝ =>
        Finset.inf' (insert (1 : ℝ) (s.image z)) (Finset.insert_nonempty _ _) id) := by
    intro s
    by_cases hs : s.Nonempty
    · have heq : (fun z : pcZ T → ℝ =>
            Finset.inf' (insert (1 : ℝ) (s.image z)) (Finset.insert_nonempty _ _) id) =
          fun z => min (1 : ℝ) (s.inf' hs z) := by
        ext z; rw [Finset.inf'_insert (hs.image z), Finset.inf'_image]; rfl
      rw [heq]
      exact continuous_const.min (hinf_ne s hs)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hs]
      have heq : (fun z : pcZ T → ℝ =>
            Finset.inf' (insert (1 : ℝ) ((∅ : Finset (pcZ T)).image z))
              (Finset.insert_nonempty _ _) id) = fun _ => 1 := by ext z; simp
      rw [heq]; exact continuous_const
  exact measurableSet_orderPolytope.inter
    ((measurableSet_le (hcont_sup (pcZ_A T)).measurable (hcont_inf (pcZ_U T)).measurable).inter
     (measurableSet_le (hcont_sup (pcZ_F T)).measurable (hcont_inf (pcZ_B T)).measurable))

private lemma pc_cohort_props {T : Finset α} (hP : HasPrivateCohortsCommonGate T) (σ : Fin 3 ≃ T) :
    (∀ m : Fin 3, privateCohort T (σ m).1 ⊆ allPrivate T) ∧
    (∀ m : Fin 3, ∀ d ∈ privateCohort T (σ m).1, d < (σ m).1) ∧
    (∀ m n : Fin 3, m ≠ n → ∀ d ∈ privateCohort T (σ m).1, Incomp d (σ n).1) ∧
    (∀ m n : Fin 3, m ≠ n → Disjoint (privateCohort T (σ m).1) (privateCohort T (σ n).1)) ∧
    (∀ m n : Fin 3, m ≠ n →
      ∀ d₁ ∈ privateCohort T (σ m).1, ∀ d₂ ∈ privateCohort T (σ n).1, ¬ d₁ < d₂) ∧
    (∀ d ∈ allPrivate T, ∃! m : Fin 3, d ∈ privateCohort T (σ m).1) := by
  rcases hP with ⟨hT, hcard, _, _⟩
  have hsub : ∀ m : Fin 3, privateCohort T (σ m).1 ⊆ allPrivate T := by
    intro m d hd
    rw [privateCohort, Finset.mem_filter] at hd
    refine Finset.mem_filter.2 ⟨hd.1, ?_⟩
    rw [hd.2, Finset.card_erase_of_mem (σ m).2, hcard]
  have hlt : ∀ m : Fin 3, ∀ d ∈ privateCohort T (σ m).1, d < (σ m).1 := by
    intro m d hd
    rw [privateCohort, Finset.mem_filter] at hd
    exact lt_of_mem_lowerDist_not_mem_omission hT hd.1 (σ m).2 (by rw [hd.2]; simp)
  have hinc : ∀ m n : Fin 3, m ≠ n → ∀ d ∈ privateCohort T (σ m).1, Incomp d (σ n).1 := by
    intro m n hmn d hd
    rw [privateCohort, Finset.mem_filter] at hd
    have hne : (σ n).1 ≠ (σ m).1 := fun h => hmn (σ.injective (Subtype.ext h)).symm
    exact (mem_omissionSet.1 (by rw [hd.2]; exact Finset.mem_erase.2 ⟨hne, (σ n).2⟩)).2
  have hdisj : ∀ m n : Fin 3, m ≠ n →
      Disjoint (privateCohort T (σ m).1) (privateCohort T (σ n).1) := by
    intro m n hmn
    rw [Finset.disjoint_left]
    intro d hdm hdn
    exact (hinc m n hmn d hdm).1 (hlt n d hdn).le
  have hcross : ∀ m n : Fin 3, m ≠ n →
      ∀ d₁ ∈ privateCohort T (σ m).1, ∀ d₂ ∈ privateCohort T (σ n).1, ¬ d₁ < d₂ := by
    intro m n hmn d₁ hd₁ d₂ hd₂ hl
    exact (hinc m n hmn d₁ hd₁).1 (lt_trans hl (hlt n d₂ hd₂)).le
  have huniq : ∀ d ∈ allPrivate T, ∃! m : Fin 3, d ∈ privateCohort T (σ m).1 := by
    intro d hd
    rw [allPrivate, Finset.mem_filter] at hd
    obtain ⟨_, t, ht, hdt⟩ := mem_lowerDist.1 hd.1
    let m : Fin 3 := σ.symm ⟨t, ht⟩
    have hm_eq : (σ m).1 = t := congrArg Subtype.val (σ.apply_symm_apply ⟨t, ht⟩)
    have hom_sub : omissionSet T d ⊆ T.erase (σ m).1 := by
      intro x hx
      refine Finset.mem_erase.2 ⟨?_, (mem_omissionSet.1 hx).1⟩
      rintro rfl
      rw [hm_eq] at hx
      exact (mem_omissionSet.1 hx).2.1 hdt.le
    have hom_eq : omissionSet T d = T.erase (σ m).1 :=
      Finset.eq_of_subset_of_card_le hom_sub (by
        rw [Finset.card_erase_of_mem (σ m).2, hcard, hd.2])
    refine ⟨m, Finset.mem_filter.2 ⟨hd.1, hom_eq⟩, fun n hn => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj n m hne) hn (Finset.mem_filter.2 ⟨hd.1, hom_eq⟩)
  exact ⟨hsub, hlt, hinc, hdisj, hcross, huniq⟩

/-- Generic Fubini slice factorization for any event depending only on the `(i, j)` pair and its
private cohorts `(D i, D j)`. -/
private lemma pc_fubini_event {T : Finset α} (hP : HasPrivateCohortsCommonGate T)
    (hpriv_ne : (allPrivate T).Nonempty) (σ : Fin 3 ≃ T)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Ev : Set (α → ℝ)) (hEv : MeasurableSet Ev)
    (Eij : Set ((ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ))))
    (hmatch : ∀ v : α → ℝ, v ∈ Ev ↔
      ((v (σ i).1, v (σ j).1), (fun d : pcD T σ i => v d.1, fun d : pcD T σ j => v d.1)) ∈ Eij) :
    volume (orderPolytope α ∩ Ev) =
      ∫⁻ z in pcGoodZ T, volume (pcBlockK T σ k z) *
        volume ({q : (ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ)) |
          q.1.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ q.1.2 ∈ Icc (pcGateA T z) (pcGateU T z) ∧
          q.2.1 ∈ scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min q.1.1 (pcGateB T z)) ∧
          q.2.2 ∈ scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min q.1.2 (pcGateB T z)) ∧
          q ∈ Eij}) := by
  classical
  obtain ⟨hpc_sub, hpc_lt, hpc_incomp, hpc_disj, hpc_no_cross, hpriv_mem_unique⟩ :=
    pc_cohort_props hP σ
  rcases hP with ⟨hT, _, _, hunif⟩
  let Idx := pcZ T ⊕ (Option (pcD T σ k) ⊕ ((Unit ⊕ Unit) ⊕ (pcD T σ i ⊕ pcD T σ j)))
  let toα : Idx → α := fun s =>
    match s with
    | .inl w => w.1
    | .inr (.inl none) => (σ k).1
    | .inr (.inl (some d)) => d.1
    | .inr (.inr (.inl (.inl ()))) => (σ i).1
    | .inr (.inr (.inl (.inr ()))) => (σ j).1
    | .inr (.inr (.inr (.inl d))) => d.1
    | .inr (.inr (.inr (.inr d))) => d.1
  have htoα_inj : Function.Injective toα := by
    have hne_σ : ∀ a b : Fin 3, a ≠ b → (σ a).1 ≠ (σ b).1 :=
      fun a b hab h => hab (σ.injective (Subtype.ext h))
    have hT_disj_priv : ∀ t ∈ T, ∀ d ∈ allPrivate T, t ≠ d := by
      intro t ht d hd h; subst h
      exact (mem_lowerDist.1 (Finset.mem_filter.1 hd).1).1 ht
    have hZ_notT : ∀ (w : pcZ T) (m : Fin 3), w.1 ≠ (σ m).1 :=
      fun w m h => (Finset.mem_compl.1 w.2) (Finset.mem_union_left _ (h ▸ (σ m).2))
    have hZ_notD : ∀ (w : pcZ T) (m : Fin 3) (d : pcD T σ m), w.1 ≠ d.1 :=
      fun w m d h => (Finset.mem_compl.1 w.2) (Finset.mem_union_right _ (h ▸ hpc_sub m d.2))
    have hD_ne : ∀ (m n : Fin 3), m ≠ n → ∀ (d : pcD T σ m) (d' : pcD T σ n), d.1 ≠ d'.1 :=
      fun m n hmn d d' h => Finset.disjoint_left.1 (hpc_disj m n hmn) d.2 (h ▸ d'.2)
    intro a b hab
    rcases a with w | (none | d) | ((⟨⟩ | ⟨⟩) | (d | d)) <;>
      rcases b with w' | (none | d') | ((⟨⟩ | ⟨⟩) | (d' | d')) <;>
      dsimp only [toα] at hab
    all_goals first
      | rfl
      | exact congrArg Sum.inl (Subtype.ext hab)
      | exact congrArg (fun x => Sum.inr (Sum.inl (some x))) (Subtype.ext hab)
      | exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) (Subtype.ext hab)
      | exact congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) (Subtype.ext hab)
      | exact False.elim (hZ_notT _ _ hab)
      | exact False.elim (hZ_notT _ _ hab.symm)
      | exact False.elim (hZ_notD _ _ _ hab)
      | exact False.elim (hZ_notD _ _ _ hab.symm)
      | exact False.elim (hne_σ _ _ hij hab)
      | exact False.elim (hne_σ _ _ hij.symm hab)
      | exact False.elim (hne_σ _ _ hik hab)
      | exact False.elim (hne_σ _ _ hik.symm hab)
      | exact False.elim (hne_σ _ _ hjk hab)
      | exact False.elim (hne_σ _ _ hjk.symm hab)
      | exact False.elim (hT_disj_priv _ (σ _).2 _ (hpc_sub _ d'.2) hab)
      | exact False.elim (hT_disj_priv _ (σ _).2 _ (hpc_sub _ d.2) hab.symm)
      | exact False.elim (hD_ne _ _ hij d d' hab)
      | exact False.elim (hD_ne _ _ hij.symm d d' hab)
      | exact False.elim (hD_ne _ _ hik d d' hab)
      | exact False.elim (hD_ne _ _ hik.symm d d' hab)
      | exact False.elim (hD_ne _ _ hjk d d' hab)
      | exact False.elim (hD_ne _ _ hjk.symm d d' hab)
  have htoα_surj : Function.Surjective toα := by
    intro x
    by_cases hxT : x ∈ T
    · let m := σ.symm ⟨x, hxT⟩
      have hm : (σ m).1 = x := congrArg Subtype.val (σ.apply_symm_apply ⟨x, hxT⟩)
      rcases fin3_exhaustive i j k m hij hik hjk with rfl | rfl | rfl
      · exact ⟨.inr (.inr (.inl (.inl ()))), hm⟩
      · exact ⟨.inr (.inr (.inl (.inr ()))), hm⟩
      · exact ⟨.inr (.inl none), hm⟩
    · by_cases hxP : x ∈ allPrivate T
      · obtain ⟨m, hm, _⟩ := hpriv_mem_unique x hxP
        rcases fin3_exhaustive i j k m hij hik hjk with rfl | rfl | rfl
        · exact ⟨.inr (.inr (.inr (.inl ⟨x, hm⟩))), rfl⟩
        · exact ⟨.inr (.inr (.inr (.inr ⟨x, hm⟩))), rfl⟩
        · exact ⟨.inr (.inl (some ⟨x, hm⟩)), rfl⟩
      · exact ⟨.inl ⟨x, Finset.mem_compl.2 (by rw [Finset.mem_union]; tauto)⟩, rfl⟩
  let eIdx : Idx ≃ α := Equiv.ofBijective toα ⟨htoα_inj, htoα_surj⟩
  let e1 : (α → ℝ) ≃ᵐ (Idx → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Idx => ℝ) eIdx.symm
  let e2 : (Idx → ℝ) ≃ᵐ
      (pcZ T → ℝ) × ((Option (pcD T σ k) ⊕ ((Unit ⊕ Unit) ⊕ (pcD T σ i ⊕ pcD T σ j))) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  let e3 : ((Option (pcD T σ k) ⊕ ((Unit ⊕ Unit) ⊕ (pcD T σ i ⊕ pcD T σ j))) → ℝ) ≃ᵐ
      (Option (pcD T σ k) → ℝ) × (((Unit ⊕ Unit) ⊕ (pcD T σ i ⊕ pcD T σ j)) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  let e4 : (((Unit ⊕ Unit) ⊕ (pcD T σ i ⊕ pcD T σ j)) → ℝ) ≃ᵐ
      ((Unit ⊕ Unit) → ℝ) × ((pcD T σ i ⊕ pcD T σ j) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  let e5a : ((Unit ⊕ Unit) → ℝ) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ Unit => ℝ)).trans
      ((MeasurableEquiv.funUnique Unit ℝ).prodCongr (MeasurableEquiv.funUnique Unit ℝ))
  let e5b : ((pcD T σ i ⊕ pcD T σ j) → ℝ) ≃ᵐ (pcD T σ i → ℝ) × (pcD T σ j → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)
  let eFull := e1.trans (e2.trans ((MeasurableEquiv.refl (pcZ T → ℝ)).prodCongr
    (e3.trans ((MeasurableEquiv.refl (Option (pcD T σ k) → ℝ)).prodCongr
      (e4.trans (e5a.prodCongr e5b))))))
  have heFull : MeasurePreserving eFull volume volume := by
    have hm1 : MeasurePreserving e1 volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Idx => ℝ) eIdx.symm
    have hm2 : MeasurePreserving e2 volume volume :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
    have hm3 : MeasurePreserving e3 volume volume :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
    have hm4 : MeasurePreserving e4 volume volume :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
    have hm5a : MeasurePreserving e5a volume volume :=
      ((volume_preserving_funUnique Unit ℝ).prod (volume_preserving_funUnique Unit ℝ)).comp
        (volume_measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ Unit => ℝ))
    have hm5b : MeasurePreserving e5b volume volume :=
      volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)
    exact ((((MeasurePreserving.id _).prod
      (((MeasurePreserving.id _).prod ((hm5a.prod hm5b).comp hm4)).comp hm3)).comp hm2).comp hm1)
  have hev : ∀ (z : pcZ T → ℝ) (wk : Option (pcD T σ k) → ℝ)
      (xi xj : ℝ) (yi : pcD T σ i → ℝ) (yj : pcD T σ j → ℝ),
      let v := eFull.symm (z, (wk, ((xi, xj), (yi, yj))))
      (∀ w : pcZ T, v w.1 = z w) ∧
      v (σ k).1 = wk none ∧ (∀ d : pcD T σ k, v d.1 = wk (some d)) ∧
      v (σ i).1 = xi ∧ v (σ j).1 = xj ∧
      (∀ d : pcD T σ i, v d.1 = yi d) ∧ (∀ d : pcD T σ j, v d.1 = yj d) := by
    intro z wk xi xj yi yj
    have hidx : ∀ s : Idx, eFull.symm (z, (wk, ((xi, xj), (yi, yj)))) (toα s) =
        match s with
        | .inl w => z w
        | .inr (.inl o) => wk o
        | .inr (.inr (.inl (.inl ()))) => xi
        | .inr (.inr (.inl (.inr ()))) => xj
        | .inr (.inr (.inr (.inl d))) => yi d
        | .inr (.inr (.inr (.inr d))) => yj d := by
      intro s
      have hstep : eFull.symm (z, (wk, ((xi, xj), (yi, yj)))) (eIdx s) =
          e1 (eFull.symm (z, (wk, ((xi, xj), (yi, yj))))) s := by
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Idx => ℝ) eIdx.symm
          (eFull.symm (z, (wk, ((xi, xj), (yi, yj))))) (eIdx s)
        rw [eIdx.symm_apply_apply] at h
        exact h.symm
      change eFull.symm (z, (wk, ((xi, xj), (yi, yj)))) (eIdx s) = _
      rw [hstep]
      have he1 : e1 (eFull.symm (z, (wk, ((xi, xj), (yi, yj))))) =
          (e2.trans ((MeasurableEquiv.refl (pcZ T → ℝ)).prodCongr
            (e3.trans ((MeasurableEquiv.refl (Option (pcD T σ k) → ℝ)).prodCongr
              (e4.trans (e5a.prodCongr e5b)))))).symm (z, (wk, ((xi, xj), (yi, yj)))) := by
        simp [eFull]
      rw [he1]
      rcases s with w | o | ((⟨⟩ | ⟨⟩) | (d | d)) <;> rfl
    exact ⟨fun w => hidx (.inl w), hidx (.inr (.inl none)), fun d => hidx (.inr (.inl (some d))),
      hidx (.inr (.inr (.inl (.inl ())))), hidx (.inr (.inr (.inl (.inr ())))),
      fun d => hidx (.inr (.inr (.inr (.inl d)))), fun d => hidx (.inr (.inr (.inr (.inr d))))⟩
  have hmem_OP : ∀ (z : pcZ T → ℝ) (wk : Option (pcD T σ k) → ℝ)
      (xi xj : ℝ) (yi : pcD T σ i → ℝ) (yj : pcD T σ j → ℝ),
      eFull.symm (z, (wk, ((xi, xj), (yi, yj)))) ∈ orderPolytope α ↔
        z ∈ pcGoodZ T ∧ wk ∈ pcBlockK T σ k z ∧
        xi ∈ Icc (pcGateA T z) (pcGateU T z) ∧ xj ∈ Icc (pcGateA T z) (pcGateU T z) ∧
        yi ∈ scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min xi (pcGateB T z)) ∧
        yj ∈ scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min xj (pcGateB T z)) := by
    intro z wk xi xj yi yj
    obtain ⟨hvZ, hvσk, hvDk, hvσi, hvσj, hvDi, hvDj⟩ := hev z wk xi xj yi yj
    set v := eFull.symm (z, (wk, ((xi, xj), (yi, yj))))
    constructor
    · rintro ⟨hord, h01⟩
      have hz_OP : z ∈ orderPolytope (pcZ T) :=
        ⟨fun a b hab => by rw [← hvZ a, ← hvZ b]; exact hord a.1 b.1 hab,
         fun a => by rw [← hvZ a]; exact h01 a.1⟩
      have hT_Icc : ∀ m : Fin 3, v (σ m).1 ∈ Icc (pcGateA T z) (pcGateU T z) := fun m => by
        refine ⟨(pcGateA_le_iff T z _).2 ⟨(h01 _).1, fun w hw => ?_⟩,
                (le_pcGateU_iff T z _).2 ⟨(h01 _).2, fun w hw => ?_⟩⟩
        · simp only [pcZ_A, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨t, ht, hwt⟩ := hw
          have hwσ : w.1 < (σ m).1 :=
            ((hunif w.1 (Finset.mem_compl.1 w.2)).1 t ht (σ m).1 (σ m).2).1.1 hwt
          rw [← hvZ w]; exact hord w.1 (σ m).1 hwσ
        · simp only [pcZ_U, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨t, ht, htw⟩ := hw
          have hσw : (σ m).1 < w.1 :=
            ((hunif w.1 (Finset.mem_compl.1 w.2)).1 t ht (σ m).1 (σ m).2).2.1 htw
          rw [← hvZ w]; exact hord (σ m).1 w.1 hσw
      have hD_sc : ∀ m : Fin 3, (fun d : pcD T σ m => v d.1) ∈
          scaledOrderPolytope (pcD T σ m) (pcGateF T z) (min (v (σ m).1) (pcGateB T z)) := by
        intro m
        refine ⟨fun d₁ d₂ hl => hord d₁.1 d₂.1 hl, fun d => ⟨?_, le_min ?_ ?_⟩⟩
        · refine (pcGateF_le_iff T z _).2 ⟨(h01 d.1).1, fun w hw => ?_⟩
          simp only [pcZ_F, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨d', hd', hwd'⟩ := hw
          have hwd : w.1 < d.1 :=
            ((hunif w.1 (Finset.mem_compl.1 w.2)).2 d' hd' d.1 (hpc_sub m d.2)).1.1 hwd'
          rw [← hvZ w]; exact hord w.1 d.1 hwd
        · exact hord d.1 (σ m).1 (hpc_lt m d.1 d.2)
        · refine (le_pcGateB_iff T z _).2 ⟨(h01 d.1).2, fun w hw => ?_⟩
          simp only [pcZ_B, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          obtain ⟨d', hd', hd'w⟩ := hw
          have hdw : d.1 < w.1 :=
            ((hunif w.1 (Finset.mem_compl.1 w.2)).2 d' hd' d.1 (hpc_sub m d.2)).2.1 hd'w
          rw [← hvZ w]; exact hord d.1 w.1 hdw
      have hAU : pcGateA T z ≤ pcGateU T z := (hT_Icc i).1.trans (hT_Icc i).2
      have hFB : pcGateF T z ≤ pcGateB T z := by
        obtain ⟨d₀, hd₀⟩ := hpriv_ne
        obtain ⟨m, hm, _⟩ := hpriv_mem_unique d₀ hd₀
        have hmem := (hD_sc m).2 ⟨d₀, hm⟩
        exact hmem.1.trans (hmem.2.trans (min_le_right _ _))
      refine ⟨⟨hz_OP, hAU, hFB⟩, ⟨hvσk ▸ hT_Icc k, ?_⟩, hvσi ▸ hT_Icc i, hvσj ▸ hT_Icc j, ?_, ?_⟩
      · have h1 := hD_sc k; rw [hvσk] at h1
        convert h1 using 1; exact funext fun d => (hvDk d).symm
      · have h1 := hD_sc i; rw [hvσi] at h1
        convert h1 using 1; exact funext fun d => (hvDi d).symm
      · have h1 := hD_sc j; rw [hvσj] at h1
        convert h1 using 1; exact funext fun d => (hvDj d).symm
    · rintro ⟨⟨hz_OP, _, _⟩, hwk, hxi, hxj, hyi, hyj⟩
      have hA_lo : 0 ≤ pcGateA T z := (pcGateA_le_iff T z _).1 le_rfl |>.1
      have hU_hi : pcGateU T z ≤ 1 := (le_pcGateU_iff T z _).1 le_rfl |>.1
      have hF_lo : 0 ≤ pcGateF T z := (pcGateF_le_iff T z _).1 le_rfl |>.1
      have hB_hi : pcGateB T z ≤ 1 := (le_pcGateB_iff T z _).1 le_rfl |>.1
      have hT_Icc : ∀ m : Fin 3, v (σ m).1 ∈ Icc (pcGateA T z) (pcGateU T z) := fun m => by
        rcases fin3_exhaustive i j k m hij hik hjk with rfl | rfl | rfl
        · rw [hvσi]; exact hxi
        · rw [hvσj]; exact hxj
        · rw [hvσk]; exact hwk.1
      have hD_sc : ∀ m : Fin 3, (fun d : pcD T σ m => v d.1) ∈
          scaledOrderPolytope (pcD T σ m) (pcGateF T z) (min (v (σ m).1) (pcGateB T z)) := by
        intro m
        rcases fin3_exhaustive i j k m hij hik hjk with rfl | rfl | rfl
        · rw [hvσi]; convert hyi using 1; exact funext hvDi
        · rw [hvσj]; convert hyj using 1; exact funext hvDj
        · rw [hvσk]; convert hwk.2 using 1; exact funext hvDk
      have hblock_v : ∀ s : Idx, (∃ w : pcZ T, toα s = w.1) ∨ (∃ m : Fin 3, toα s = (σ m).1) ∨
          (∃ m : Fin 3, ∃ d : pcD T σ m, toα s = d.1) := by
        rintro (w | (none | d) | ((⟨⟩ | ⟨⟩) | (d | d)))
        · exact Or.inl ⟨w, rfl⟩
        · exact Or.inr (Or.inl ⟨k, rfl⟩)
        · exact Or.inr (Or.inr ⟨k, d, rfl⟩)
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inl ⟨j, rfl⟩)
        · exact Or.inr (Or.inr ⟨i, d, rfl⟩)
        · exact Or.inr (Or.inr ⟨j, d, rfl⟩)
      refine ⟨fun a b hab => ?_, fun a => ?_⟩
      · obtain ⟨sa, rfl⟩ := htoα_surj a
        obtain ⟨sb, rfl⟩ := htoα_surj b
        rcases hblock_v sa with ⟨wa, ha_eq⟩ | ⟨ma, ha_eq⟩ | ⟨ma, da, ha_eq⟩ <;>
          rcases hblock_v sb with ⟨wb, hb_eq⟩ | ⟨mb, hb_eq⟩ | ⟨mb, db, hb_eq⟩ <;>
          rw [ha_eq, hb_eq] at hab ⊢ <;>
          first
          | (rw [hvZ wa, hvZ wb]; exact hz_OP.1 wa wb hab)
          | (rw [hvZ wa]
             have hm : wa ∈ pcZ_A T :=
               Finset.mem_filter.2 ⟨Finset.mem_univ _, (σ mb).1, (σ mb).2, hab⟩
             exact ((pcGateA_le_iff T z _).1 (hT_Icc mb).1).2 wa hm)
          | (rw [hvZ wa]
             have hm : wa ∈ pcZ_F T :=
               Finset.mem_filter.2 ⟨Finset.mem_univ _, db.1, hpc_sub mb db.2, hab⟩
             exact ((pcGateF_le_iff T z _).1 ((hD_sc mb).2 db).1).2 wa hm)
          | (rw [hvZ wb]
             have hm : wb ∈ pcZ_U T :=
               Finset.mem_filter.2 ⟨Finset.mem_univ _, (σ ma).1, (σ ma).2, hab⟩
             exact ((le_pcGateU_iff T z _).1 (hT_Icc ma).2).2 wb hm)
          | exact False.elim (hT.not_le (σ ma).2 (σ mb).2 hab.ne hab.le)
          | (have hl : (σ ma).1 < (σ mb).1 := lt_trans hab (hpc_lt mb db.1 db.2)
             exact False.elim (hT.not_le (σ ma).2 (σ mb).2 hl.ne hl.le))
          | (rw [hvZ wb]
             have hm : wb ∈ pcZ_B T :=
               Finset.mem_filter.2 ⟨Finset.mem_univ _, da.1, hpc_sub ma da.2, hab⟩
             exact (((hD_sc ma).2 da).2.trans (min_le_right _ _)).trans
               (((le_pcGateB_iff T z _).1 le_rfl).2 wb hm))
          | (by_cases hmeq : ma = mb
             · subst hmeq; exact ((hD_sc ma).2 da).2.trans (min_le_left _ _)
             · exact False.elim ((hpc_incomp ma mb hmeq da.1 da.2).1 hab.le))
          | (by_cases hmeq : ma = mb
             · subst hmeq; exact (hD_sc ma).1 da db hab
             · exact False.elim (hpc_no_cross ma mb hmeq da.1 da.2 db.1 db.2 hab))
      · obtain ⟨s, rfl⟩ := htoα_surj a
        rcases hblock_v s with ⟨w, hw⟩ | ⟨m, hm⟩ | ⟨m, d, hd⟩
        · rw [hw, hvZ w]; exact hz_OP.2 w
        · rw [hm]; exact ⟨hA_lo.trans (hT_Icc m).1, (hT_Icc m).2.trans hU_hi⟩
        · rw [hd]
          exact ⟨hF_lo.trans ((hD_sc m).2 d).1,
            (((hD_sc m).2 d).2.trans (min_le_right _ _)).trans hB_hi⟩
  have hpre_meas : MeasurableSet (eFull.symm ⁻¹' (orderPolytope α ∩ Ev)) :=
    eFull.symm.measurable (measurableSet_orderPolytope.inter hEv)
  calc volume (orderPolytope α ∩ Ev)
      = volume (eFull ⁻¹' (eFull.symm ⁻¹' (orderPolytope α ∩ Ev))) := by congr 1; ext v; simp
    _ = volume (eFull.symm ⁻¹' (orderPolytope α ∩ Ev)) := heFull.measure_preimage_equiv _
    _ = ∫⁻ z : pcZ T → ℝ, volume {q | eFull.symm (z, q) ∈ orderPolytope α ∩ Ev} := by
        rw [Measure.volume_eq_prod, Measure.prod_apply hpre_meas]; rfl
    _ = ∫⁻ z : pcZ T → ℝ, (pcGoodZ T).indicator (fun z =>
          volume (pcBlockK T σ k z) *
          volume ({q : (ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ)) |
            q.1.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ q.1.2 ∈ Icc (pcGateA T z) (pcGateU T z) ∧
            q.2.1 ∈ scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min q.1.1 (pcGateB T z)) ∧
            q.2.2 ∈ scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min q.1.2 (pcGateB T z)) ∧
            q ∈ Eij})) z := by
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ pcGoodZ T
        · rw [Set.indicator_of_mem hz]
          have hprod_eq : {q | eFull.symm (z, q) ∈ orderPolytope α ∩ Ev} =
              pcBlockK T σ k z ×ˢ {q : (ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ)) |
                q.1.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧
                q.1.2 ∈ Icc (pcGateA T z) (pcGateU T z) ∧
                q.2.1 ∈ scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min q.1.1 (pcGateB T z)) ∧
                q.2.2 ∈ scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min q.1.2 (pcGateB T z)) ∧
                q ∈ Eij} := by
            ext ⟨wk, ⟨⟨xi, xj⟩, ⟨yi, yj⟩⟩⟩
            have hev' := hev z wk xi xj yi yj
            have hEv_iff : eFull.symm (z, (wk, ((xi, xj), (yi, yj)))) ∈ Ev ↔
                ((xi, xj), (yi, yj)) ∈ Eij := by
              rw [hmatch]
              have hf1 :
                  (fun d : pcD T σ i => eFull.symm (z, (wk, ((xi, xj), (yi, yj)))) d.1) = yi :=
                funext hev'.2.2.2.2.2.1
              have hf2 :
                  (fun d : pcD T σ j => eFull.symm (z, (wk, ((xi, xj), (yi, yj)))) d.1) = yj :=
                funext hev'.2.2.2.2.2.2
              rw [hev'.2.2.2.1, hev'.2.2.2.2.1, hf1, hf2]
            simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff, hmem_OP, hEv_iff,
              hz, true_and]
            tauto
          rw [hprod_eq, Measure.volume_eq_prod, Measure.prod_prod]
        · rw [Set.indicator_of_notMem hz]
          have hemp : {q | eFull.symm (z, q) ∈ orderPolytope α ∩ Ev} = ∅ := by
            ext ⟨wk, ⟨⟨xi, xj⟩, ⟨yi, yj⟩⟩⟩
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hmem_OP, Set.mem_empty_iff_false,
              iff_false]
            intro ⟨⟨hz', _⟩, _⟩; exact hz hz'
          rw [hemp, measure_empty]
    _ = ∫⁻ z in pcGoodZ T, volume (pcBlockK T σ k z) *
          volume ({q : (ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ)) |
            q.1.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ q.1.2 ∈ Icc (pcGateA T z) (pcGateU T z) ∧
            q.2.1 ∈ scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min q.1.1 (pcGateB T z)) ∧
            q.2.2 ∈ scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min q.1.2 (pcGateB T z)) ∧
            q ∈ Eij}) :=
        lintegral_indicator (measurableSet_pcGoodZ T) _

private lemma pc_volume_comp {T : Finset α} (hP : HasPrivateCohortsCommonGate T)
    (hpriv_ne : (allPrivate T).Nonempty) (σ : Fin 3 ≃ T)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    volume (orderPolytope α ∩ {v : α → ℝ | v (σ i).1 < v (σ j).1}) =
      ∫⁻ z in pcGoodZ T, volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ i)) *
        volume (orderPolytope (pcD T σ j)) *
        ENNReal.ofReal (cohortK ((privateCohort T (σ i).1).card + 1)
          ((privateCohort T (σ j).1).card + 1)
          (pcGateA T z - pcGateF T z) (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z)) := by
  let ri : ℕ := (privateCohort T (σ i).1).card + 1
  let rj : ℕ := (privateCohort T (σ j).1).card + 1
  have hri : 1 ≤ ri := Nat.succ_le_succ (Nat.zero_le _)
  have hrj : 1 ≤ rj := Nat.succ_le_succ (Nat.zero_le _)
  have hci : Fintype.card (pcD T σ i) = ri - 1 := by simp [pcD, ri]
  have hcj : Fintype.card (pcD T σ j) = rj - 1 := by simp [pcD, rj]
  rw [pc_fubini_event hP hpriv_ne σ i j k hij hik hjk
    {v | v (σ i).1 < v (σ j).1} (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
    {q | q.1.1 < q.1.2} (fun _ => Iff.rfl)]
  refine setLIntegral_congr_fun (measurableSet_pcGoodZ T) fun z hz => ?_
  let Slice : Set ((ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ))) :=
    {q | q.1.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ q.1.2 ∈ Icc (pcGateA T z) (pcGateU T z) ∧
      q.2.1 ∈ scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min q.1.1 (pcGateB T z)) ∧
      q.2.2 ∈ scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min q.1.2 (pcGateB T z)) ∧
      q.1.1 < q.1.2}
  have hSlice_meas : MeasurableSet Slice :=
    ((measurable_fst.comp measurable_fst) measurableSet_Icc).inter
    (((measurable_snd.comp measurable_fst) measurableSet_Icc).inter
    ((measurableSet_scaled_slice (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd) (pcGateF T z) (pcGateB T z)).inter
    ((measurableSet_scaled_slice (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd) (pcGateF T z) (pcGateB T z)).inter
      (measurableSet_lt (measurable_fst.comp measurable_fst)
        (measurable_snd.comp measurable_fst)))))
  have hvol : volume Slice = volume (orderPolytope (pcD T σ i)) *
      volume (orderPolytope (pcD T σ j)) *
      ENNReal.ofReal (cohortK ri rj (pcGateA T z - pcGateF T z)
        (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hSlice_meas]
    have hinner : ∀ p : ℝ × ℝ, volume (Prod.mk p ⁻¹' Slice) =
        if p.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ p.2 ∈ Ioc p.1 (pcGateU T z) then
          volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
          ENNReal.ofReal ((min p.1 (pcGateB T z) - pcGateF T z) ^ (ri - 1) *
            (min p.2 (pcGateB T z) - pcGateF T z) ^ (rj - 1)) else 0 := by
      intro ⟨xi, xj⟩
      by_cases hp : xi ∈ Icc (pcGateA T z) (pcGateU T z) ∧ xj ∈ Ioc xi (pcGateU T z)
      · simp only [hp.1, hp.2, and_self, ↓reduceIte]
        have hx_j : xj ∈ Icc (pcGateA T z) (pcGateU T z) := ⟨hp.1.1.trans hp.2.1.le, hp.2.2⟩
        have hFi : pcGateF T z ≤ min xi (pcGateB T z) :=
          le_min ((pcGateF_le_pcGateA T z).trans hp.1.1) hz.2.2
        have hFj : pcGateF T z ≤ min xj (pcGateB T z) :=
          le_min ((pcGateF_le_pcGateA T z).trans hx_j.1) hz.2.2
        have hset : Prod.mk (xi, xj) ⁻¹' Slice =
            scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min xi (pcGateB T z)) ×ˢ
            scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min xj (pcGateB T z)) := by
          ext ⟨yi, yj⟩
          simp only [Set.mem_preimage, Set.mem_prod, Slice, Set.mem_ofPred_eq,
            hp.1, hx_j, hp.2.1, true_and, and_true]
        rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
          volume_scaledOrderPolytope (pcD T σ i) hFi, volume_scaledOrderPolytope (pcD T σ j) hFj,
          hci, hcj, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.2 hFi) _)]
        ring
      · simp only [hp, ↓reduceIte]
        have hemp : Prod.mk (xi, xj) ⁻¹' Slice = ∅ := by
          ext ⟨yi, yj⟩
          simp only [Set.mem_preimage, Slice, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _, _, hlt⟩; exact hp ⟨h1, hlt, h2.2⟩
        rw [hemp, measure_empty]
    simp_rw [hinner]
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        if p.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ p.2 ∈ Ioc p.1 (pcGateU T z) then
          volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
          ENNReal.ofReal ((min p.1 (pcGateB T z) - pcGateF T z) ^ (ri - 1) *
            (min p.2 (pcGateB T z) - pcGateF T z) ^ (rj - 1)) else 0) :=
      Measurable.ite
        ((measurable_fst measurableSet_Icc).inter
          ((measurableSet_lt measurable_fst measurable_snd).inter
           (measurableSet_le measurable_snd measurable_const)))
        (measurable_const.mul
          ((((measurable_fst.min measurable_const).sub measurable_const).pow_const _).mul
           (((measurable_snd.min measurable_const).sub measurable_const).pow_const _)
          |>.ennreal_ofReal))
        measurable_const
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
    have hpull : (∫⁻ xi : ℝ, ∫⁻ xj : ℝ,
          if xi ∈ Icc (pcGateA T z) (pcGateU T z) ∧ xj ∈ Ioc xi (pcGateU T z) then
            volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
            ENNReal.ofReal ((min xi (pcGateB T z) - pcGateF T z) ^ (ri - 1) *
              (min xj (pcGateB T z) - pcGateF T z) ^ (rj - 1)) else 0) =
        volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
        ∫⁻ xi in Icc (pcGateA T z) (pcGateU T z), ∫⁻ xj in Ioc xi (pcGateU T z),
          ENNReal.ofReal ((min xi (pcGateB T z) - pcGateF T z) ^ (ri - 1) *
            (min xj (pcGateB T z) - pcGateF T z) ^ (rj - 1)) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top volume_orderPolytope_ne_top
        volume_orderPolytope_ne_top), ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun xi => ?_
      by_cases hxi : xi ∈ Icc (pcGateA T z) (pcGateU T z)
      · rw [Set.indicator_of_mem hxi, ← lintegral_const_mul' _ _
          (ENNReal.mul_ne_top volume_orderPolytope_ne_top volume_orderPolytope_ne_top),
          ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun xj => ?_
        by_cases hxj : xj ∈ Ioc xi (pcGateU T z) <;> simp [hxi, hxj]
      · rw [Set.indicator_of_notMem hxi]; simp [hxi]
    rw [hpull, lintegral_Icc_Ioc_cohortK hri hrj (pcGateF_le_pcGateA T z) hz.2.2 hz.2.1]
  change volume (pcBlockK T σ k z) * volume Slice = _
  rw [hvol]; ring

private lemma pc_volume_pin {T : Finset α} (hP : HasPrivateCohortsCommonGate T)
    (hpriv_ne : (allPrivate T).Nonempty) (σ : Fin 3 ≃ T)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    volume (orderPolytope α ∩ {v : α → ℝ | ∃ d ∈ privateCohort T (σ j).1, v (σ i).1 < v d}) =
      ∫⁻ z in pcGoodZ T, volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ i)) *
        volume (orderPolytope (pcD T σ j)) *
        ENNReal.ofReal (cohortP ((privateCohort T (σ i).1).card + 1)
          ((privateCohort T (σ j).1).card + 1)
          (pcGateA T z - pcGateF T z) (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z)) := by
  let ri : ℕ := (privateCohort T (σ i).1).card + 1
  let rj : ℕ := (privateCohort T (σ j).1).card + 1
  have hri : 1 ≤ ri := Nat.succ_le_succ (Nat.zero_le _)
  have hrj : 1 ≤ rj := Nat.succ_le_succ (Nat.zero_le _)
  have hci : Fintype.card (pcD T σ i) = ri - 1 := by simp [pcD, ri]
  have hcj : Fintype.card (pcD T σ j) = rj - 1 := by simp [pcD, rj]
  have hEv_meas : MeasurableSet {v : α → ℝ | ∃ d ∈ privateCohort T (σ j).1, v (σ i).1 < v d} := by
    have heq : {v : α → ℝ | ∃ d ∈ privateCohort T (σ j).1, v (σ i).1 < v d} =
        ⋃ d : pcD T σ j, {v : α → ℝ | v (σ i).1 < v d.1} := by ext v; simp [pcD]
    rw [heq]
    exact MeasurableSet.iUnion fun d =>
      measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
  rw [pc_fubini_event hP hpriv_ne σ i j k hij hik hjk
    {v | ∃ d ∈ privateCohort T (σ j).1, v (σ i).1 < v d} hEv_meas
    {q | ∃ d : pcD T σ j, q.1.1 < q.2.2 d} (fun v => by simp [pcD])]
  refine setLIntegral_congr_fun (measurableSet_pcGoodZ T) fun z hz => ?_
  let Slice : Set ((ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ))) :=
    {q | q.1.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ q.1.2 ∈ Icc (pcGateA T z) (pcGateU T z) ∧
      q.2.1 ∈ scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min q.1.1 (pcGateB T z)) ∧
      q.2.2 ∈ scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min q.1.2 (pcGateB T z)) ∧
      ∃ d : pcD T σ j, q.1.1 < q.2.2 d}
  have hEij_meas : MeasurableSet {q : (ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ)) |
      ∃ d : pcD T σ j, q.1.1 < q.2.2 d} := by
    have heq : {q : (ℝ × ℝ) × ((pcD T σ i → ℝ) × (pcD T σ j → ℝ)) |
          ∃ d : pcD T σ j, q.1.1 < q.2.2 d} =
        ⋃ d : pcD T σ j, {q | q.1.1 < q.2.2 d} := by ext q; simp
    rw [heq]
    exact MeasurableSet.iUnion fun d =>
      measurableSet_lt (measurable_fst.comp measurable_fst)
        ((measurable_pi_apply d).comp (measurable_snd.comp measurable_snd))
  have hSlice_meas : MeasurableSet Slice :=
    ((measurable_fst.comp measurable_fst) measurableSet_Icc).inter
    (((measurable_snd.comp measurable_fst) measurableSet_Icc).inter
    ((measurableSet_scaled_slice (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd) (pcGateF T z) (pcGateB T z)).inter
    ((measurableSet_scaled_slice (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd) (pcGateF T z) (pcGateB T z)).inter hEij_meas)))
  have hvol : volume Slice = volume (orderPolytope (pcD T σ i)) *
      volume (orderPolytope (pcD T σ j)) *
      ENNReal.ofReal (cohortP ri rj (pcGateA T z - pcGateF T z)
        (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hSlice_meas]
    have hinner : ∀ p : ℝ × ℝ, volume (Prod.mk p ⁻¹' Slice) =
        if p.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ p.2 ∈ Ioc p.1 (pcGateU T z) then
          volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
          ENNReal.ofReal ((min p.1 (pcGateB T z) - pcGateF T z) ^ (ri - 1) *
            ((min p.2 (pcGateB T z) - pcGateF T z) ^ (rj - 1) -
              (min p.1 (pcGateB T z) - pcGateF T z) ^ (rj - 1))) else 0 := by
      intro ⟨xi, xj⟩
      by_cases hp : xi ∈ Icc (pcGateA T z) (pcGateU T z) ∧ xj ∈ Ioc xi (pcGateU T z)
      · simp only [hp.1, hp.2, and_self, ↓reduceIte]
        have hx_j : xj ∈ Icc (pcGateA T z) (pcGateU T z) := ⟨hp.1.1.trans hp.2.1.le, hp.2.2⟩
        have hFi : pcGateF T z ≤ min xi (pcGateB T z) :=
          le_min ((pcGateF_le_pcGateA T z).trans hp.1.1) hz.2.2
        have hmin_le : min xi (pcGateB T z) ≤ min xj (pcGateB T z) := min_le_min_right _ hp.2.1.le
        have hset : Prod.mk (xi, xj) ⁻¹' Slice =
            scaledOrderPolytope (pcD T σ i) (pcGateF T z) (min xi (pcGateB T z)) ×ˢ
            {y ∈ scaledOrderPolytope (pcD T σ j) (pcGateF T z) (min xj (pcGateB T z)) |
              ∃ d : pcD T σ j, min xi (pcGateB T z) < y d} := by
          ext ⟨yi, yj⟩
          simp only [Set.mem_preimage, Set.mem_prod, Slice, Set.mem_ofPred_eq, hp.1, hx_j, true_and]
          constructor
          · rintro ⟨hyi, hyj, d, hl⟩
            exact ⟨hyi, hyj, d, lt_of_le_of_lt (min_le_left _ _) hl⟩
          · rintro ⟨hyi, hyj, d, hl⟩
            refine ⟨hyi, hyj, d, ?_⟩
            have hleB : yj d ≤ pcGateB T z := (hyj.2 d).2.trans (min_le_right _ _)
            by_cases hxiB : xi ≤ pcGateB T z
            · rwa [min_eq_left hxiB] at hl
            · rw [min_eq_right (le_of_not_ge hxiB)] at hl
              exact False.elim (lt_irrefl _ (lt_of_lt_of_le hl hleB))
        rw [hset, Measure.volume_eq_prod, Measure.prod_prod,
          volume_scaledOrderPolytope (pcD T σ i) hFi,
          volume_scaledOrderPolytope_diff (pcD T σ j) hFi hmin_le,
          hci, hcj, ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.2 hFi) _)]
        ring
      · simp only [hp, ↓reduceIte]
        have hemp : Prod.mk (xi, xj) ⁻¹' Slice = ∅ := by
          ext ⟨yi, yj⟩
          simp only [Set.mem_preimage, Slice, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _, hyj, d, hl⟩
          have hle : yj d ≤ xj := (hyj.2 d).2.trans (min_le_left _ _)
          exact hp ⟨h1, lt_of_lt_of_le hl hle, h2.2⟩
        rw [hemp, measure_empty]
    simp_rw [hinner]
    have hmeas : Measurable (fun p : ℝ × ℝ =>
        if p.1 ∈ Icc (pcGateA T z) (pcGateU T z) ∧ p.2 ∈ Ioc p.1 (pcGateU T z) then
          volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
          ENNReal.ofReal ((min p.1 (pcGateB T z) - pcGateF T z) ^ (ri - 1) *
            ((min p.2 (pcGateB T z) - pcGateF T z) ^ (rj - 1) -
              (min p.1 (pcGateB T z) - pcGateF T z) ^ (rj - 1))) else 0) :=
      Measurable.ite
        ((measurable_fst measurableSet_Icc).inter
          ((measurableSet_lt measurable_fst measurable_snd).inter
           (measurableSet_le measurable_snd measurable_const)))
        (measurable_const.mul
          ((((measurable_fst.min measurable_const).sub measurable_const).pow_const _).mul
           ((((measurable_snd.min measurable_const).sub measurable_const).pow_const _).sub
            (((measurable_fst.min measurable_const).sub measurable_const).pow_const _))
          |>.ennreal_ofReal))
        measurable_const
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
    have hpull : (∫⁻ xi : ℝ, ∫⁻ xj : ℝ,
          if xi ∈ Icc (pcGateA T z) (pcGateU T z) ∧ xj ∈ Ioc xi (pcGateU T z) then
            volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
            ENNReal.ofReal ((min xi (pcGateB T z) - pcGateF T z) ^ (ri - 1) *
              ((min xj (pcGateB T z) - pcGateF T z) ^ (rj - 1) -
                (min xi (pcGateB T z) - pcGateF T z) ^ (rj - 1))) else 0) =
        volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
        ∫⁻ xi in Icc (pcGateA T z) (pcGateU T z), ∫⁻ xj in Ioc xi (pcGateU T z),
          ENNReal.ofReal ((min xi (pcGateB T z) - pcGateF T z) ^ (ri - 1) *
            ((min xj (pcGateB T z) - pcGateF T z) ^ (rj - 1) -
              (min xi (pcGateB T z) - pcGateF T z) ^ (rj - 1))) := by
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top volume_orderPolytope_ne_top
        volume_orderPolytope_ne_top), ← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun xi => ?_
      by_cases hxi : xi ∈ Icc (pcGateA T z) (pcGateU T z)
      · rw [Set.indicator_of_mem hxi, ← lintegral_const_mul' _ _
          (ENNReal.mul_ne_top volume_orderPolytope_ne_top volume_orderPolytope_ne_top),
          ← lintegral_indicator measurableSet_Ioc]
        refine lintegral_congr fun xj => ?_
        by_cases hxj : xj ∈ Ioc xi (pcGateU T z) <;> simp [hxi, hxj]
      · rw [Set.indicator_of_notMem hxi]; simp [hxi]
    rw [hpull, lintegral_Icc_Ioc_cohortP hri hrj (pcGateF_le_pcGateA T z) hz.2.2 hz.2.1]
  change volume (pcBlockK T σ k z) * volume Slice = _
  rw [hvol]; ring

/-- **Private-Cohort Common-Gate Pin Bound (`≤ 8 / 45`)**
(`balance-mixed-high-M-and-private-cohorts.md` §2): for any designated antichain triple `T`
satisfying `HasPrivateCohortsCommonGate T` with canonical `≥ 2 / 3` ordering `σ`,
`pinProb T (σ 2).1 ≤ 8 / 45`. -/
theorem private_cohort_common_gate_pin_le {T : Finset α}
    (hP : HasPrivateCohortsCommonGate T) (σ : Fin 3 ≃ T)
    (hmaj : ∀ i j : Fin 3, i < j →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1)) :
    pinProb T (σ 2).1 ≤ 8 / 45 := by
  classical
  by_cases hpriv_empty : allPrivate T = ∅
  · have hpin0 : pinProb T (σ 2).1 = 0 := by
      unfold pinProb prob
      have hemp : IsEmpty {L : LinExt α // IsPinned T (σ 2).1 L} := by
        refine ⟨fun ⟨L, d, hd, hbd⟩ => ?_⟩
        rcases hP.2.2.1 d hd with h0 | h2
        · have hdt : d < (σ 2).1 :=
            lt_of_mem_lowerDist_not_mem_omission hP.1 hd (σ 2).2 (by rw [h0]; simp)
          exact lt_asymm (L.2 hdt) hbd
        · have hmem : d ∈ allPrivate T := Finset.mem_filter.2 ⟨hd, h2⟩
          rw [hpriv_empty] at hmem; exact Finset.notMem_empty d hmem
      have hzero : Nat.card {L : LinExt α // IsPinned T (σ 2).1 L} = 0 :=
        Nat.card_eq_zero.2 (Or.inl hemp)
      rw [hzero]; simp
    rw [hpin0]; norm_num
  have hpriv_ne : (allPrivate T).Nonempty := Finset.nonempty_iff_ne_empty.2 hpriv_empty
  obtain ⟨_, hpc_lt, _, _, _, hpriv_mem_unique⟩ := pc_cohort_props hP σ
  let r (m : Fin 3) : ℕ := (privateCohort T (σ m).1).card + 1
  have hr_pos : ∀ m : Fin 3, 1 ≤ r m := fun m => Nat.succ_le_succ (Nat.zero_le _)
  have hprob_lt : ∀ i j : Fin 3, i ≠ j →
      prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1) =
        polyProb (Q := α) {v | v (σ i).1 < v (σ j).1} := by
    intro i j hij
    have hne : (σ i).1 ≠ (σ j).1 := fun h => hij (σ.injective (Subtype.ext h))
    symm
    refine polyProb_eq_prob _ _
      (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)) fun L v hv => ?_
    constructor
    · intro hlt
      rcases L.before_or_before hne with h | h
      · exact h
      · exact False.elim (lt_asymm hlt (hv.1 _ _ h))
    · intro hb; exact hv.1 _ _ hb
  have hprob_pin_j : ∀ j : Fin 3,
      prob (fun L : LinExt α => ∃ d ∈ privateCohort T (σ j).1, L.Before (σ 2).1 d) =
        polyProb (Q := α) {v | ∃ d ∈ privateCohort T (σ j).1, v (σ 2).1 < v d} := by
    intro j
    have hmeas : MeasurableSet {v : α → ℝ | ∃ d ∈ privateCohort T (σ j).1, v (σ 2).1 < v d} := by
      have heq : {v : α → ℝ | ∃ d ∈ privateCohort T (σ j).1, v (σ 2).1 < v d} =
          ⋃ d : pcD T σ j, {v : α → ℝ | v (σ 2).1 < v d.1} := by ext v; simp [pcD]
      rw [heq]
      exact MeasurableSet.iUnion fun d =>
        measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    symm
    refine polyProb_eq_prob _ _ hmeas fun L v hv => ?_
    constructor
    · rintro ⟨d, hd, hlt⟩
      refine ⟨d, hd, ?_⟩
      have hne : (σ 2).1 ≠ d := fun h =>
        (mem_lowerDist.1 (Finset.mem_filter.1 hd).1).1 (h ▸ (σ 2).2)
      rcases L.before_or_before hne with h | h
      · exact h
      · exact False.elim (lt_asymm hlt (hv.1 _ _ h))
    · rintro ⟨d, hd, hb⟩; exact ⟨d, hd, hv.1 _ _ hb⟩
  have hvol_le_symm : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k → r i ≤ r j →
      prob (fun L : LinExt α => L.Before (σ j).1 (σ i).1) ≤
        prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1) ∧
      (r i : ℝ) * prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1) ≤
        (r j : ℝ) * prob (fun L : LinExt α => L.Before (σ j).1 (σ i).1) := by
    intro i j k hij hik hjk hrij
    have h1 := pc_volume_comp hP hpriv_ne σ i j k hij hik hjk
    have h2 := pc_volume_comp hP hpriv_ne σ j i k hij.symm hjk hik
    have hvol_ne : ∀ S : Set (α → ℝ), volume (orderPolytope α ∩ S) ≠ ∞ := fun S =>
      ne_top_of_le_ne_top volume_orderPolytope_ne_top (measure_mono Set.inter_subset_left)
    have hle1 : volume (orderPolytope α ∩ {v | v (σ j).1 < v (σ i).1}) ≤
        volume (orderPolytope α ∩ {v | v (σ i).1 < v (σ j).1}) := by
      rw [h1, h2]
      refine setLIntegral_mono' (measurableSet_pcGoodZ T) fun z hz => ?_
      have hK := cohortK_symm_le (hr_pos i) hrij (sub_nonneg.2 (pcGateF_le_pcGateA T z))
        (sub_nonneg.2 hz.2.2) (sub_le_sub_right hz.2.1 _)
      have hmul : volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ j)) *
            volume (orderPolytope (pcD T σ i)) =
          volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ i)) *
            volume (orderPolytope (pcD T σ j)) := by ring
      rw [hmul]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hK) _
    have hle2 : ENNReal.ofReal (r i : ℝ) *
          volume (orderPolytope α ∩ {v | v (σ i).1 < v (σ j).1}) ≤
        ENNReal.ofReal (r j : ℝ) *
          volume (orderPolytope α ∩ {v | v (σ j).1 < v (σ i).1}) := by
      rw [h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_pcGoodZ T) fun z hz => ?_
      have hK := cohortK_ratio_le (hr_pos i) hrij (sub_nonneg.2 (pcGateF_le_pcGateA T z))
        (sub_nonneg.2 hz.2.2) (sub_le_sub_right hz.2.1 _)
        (sub_le_sub_right (pcGateB_le_pcGateU hP hpriv_ne z) _)
      have hmul : volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ j)) *
            volume (orderPolytope (pcD T σ i)) =
          volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ i)) *
            volume (orderPolytope (pcD T σ j)) := by ring
      have hl : ENNReal.ofReal (r i : ℝ) * (volume (pcBlockK T σ k z) *
            volume (orderPolytope (pcD T σ i)) * volume (orderPolytope (pcD T σ j)) *
            ENNReal.ofReal (cohortK (r i) (r j) (pcGateA T z - pcGateF T z)
              (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z))) =
          volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ i)) *
            volume (orderPolytope (pcD T σ j)) *
            ENNReal.ofReal ((r i : ℝ) * cohortK (r i) (r j) (pcGateA T z - pcGateF T z)
              (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; ring
      have hr : ENNReal.ofReal (r j : ℝ) * (volume (pcBlockK T σ k z) *
            volume (orderPolytope (pcD T σ j)) * volume (orderPolytope (pcD T σ i)) *
            ENNReal.ofReal (cohortK (r j) (r i) (pcGateA T z - pcGateF T z)
              (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z))) =
          volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ i)) *
            volume (orderPolytope (pcD T σ j)) *
            ENNReal.ofReal ((r j : ℝ) * cohortK (r j) (r i) (pcGateA T z - pcGateF T z)
              (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z)) := by
        rw [hmul, ENNReal.ofReal_mul (Nat.cast_nonneg _)]; ring
      rw [hl, hr]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hK) _
    rw [hprob_lt i j hij, hprob_lt j i hij.symm]
    unfold polyProb
    have hV_pos := volume_orderPolytope_toReal_pos (Q := α)
    constructor
    · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (hvol_ne _) hle1) hV_pos.le
    · have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvol_ne _)) hle2
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _),
        ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at hreal
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hreal hV_pos.le
  have hstep_maj : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      (2 : ℝ) / 3 ≤ prob (fun L : LinExt α => L.Before (σ i).1 (σ j).1) →
      2 * r i ≤ r j := by
    intro i j k hij hik hjk hge
    have hne : (σ i).1 ≠ (σ j).1 := fun h => hij (σ.injective (Subtype.ext h))
    have hsum := prob_before_add (α := α) hne
    have hle : r i ≤ r j := by
      by_contra hlt; push Not at hlt
      have hsym := (hvol_le_symm j i k hij.symm hjk hik hlt.le).1
      linarith
    have hrat := (hvol_le_symm i j k hij hik hjk hle).2
    have hri_nn : (0 : ℝ) ≤ (r i : ℝ) := Nat.cast_nonneg _
    have hrj_nn : (0 : ℝ) ≤ (r j : ℝ) := Nat.cast_nonneg _
    have hreal : (2 * r i : ℝ) ≤ (r j : ℝ) := by nlinarith
    exact_mod_cast hreal
  have hr01 : 2 * r 0 ≤ r 1 :=
    hstep_maj 0 1 2 (by decide) (by decide) (by decide) (hmaj 0 1 (by decide))
  have hr12 : 2 * r 1 ≤ r 2 :=
    hstep_maj 1 2 0 (by decide) (by decide) (by decide) (hmaj 1 2 (by decide))
  have hpin_bound : ∀ (j k : Fin 3), (2 : Fin 3) ≠ j → (2 : Fin 3) ≠ k → j ≠ k →
      ((r 2 + r j - 1 : ℕ) : ℝ) *
        prob (fun L : LinExt α => ∃ d ∈ privateCohort T (σ j).1, L.Before (σ 2).1 d) ≤
      ((r j - 1 : ℕ) : ℝ) * prob (fun L : LinExt α => L.Before (σ 2).1 (σ j).1) := by
    intro j k h2j h2k hjk
    have h1 := pc_volume_comp hP hpriv_ne σ 2 j k h2j h2k hjk
    have h2 := pc_volume_pin hP hpriv_ne σ 2 j k h2j h2k hjk
    have hvol_ne : ∀ S : Set (α → ℝ), volume (orderPolytope α ∩ S) ≠ ∞ := fun S =>
      ne_top_of_le_ne_top volume_orderPolytope_ne_top (measure_mono Set.inter_subset_left)
    have hle : ENNReal.ofReal ((r 2 + r j - 1 : ℕ) : ℝ) *
          volume (orderPolytope α ∩ {v | ∃ d ∈ privateCohort T (σ j).1, v (σ 2).1 < v d}) ≤
        ENNReal.ofReal ((r j - 1 : ℕ) : ℝ) *
          volume (orderPolytope α ∩ {v | v (σ 2).1 < v (σ j).1}) := by
      rw [h1, h2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_pcGoodZ T) fun z hz => ?_
      have hPrat := cohortP_ratio_le (hr_pos 2) (hr_pos j)
        (sub_nonneg.2 (pcGateF_le_pcGateA T z)) (sub_nonneg.2 hz.2.2)
        (sub_le_sub_right hz.2.1 _) (sub_le_sub_right (pcGateB_le_pcGateU hP hpriv_ne z) _)
      have hl : ENNReal.ofReal ((r 2 + r j - 1 : ℕ) : ℝ) *
            (volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ 2)) *
              volume (orderPolytope (pcD T σ j)) *
              ENNReal.ofReal (cohortP (r 2) (r j) (pcGateA T z - pcGateF T z)
                (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z))) =
          volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ 2)) *
            volume (orderPolytope (pcD T σ j)) *
            ENNReal.ofReal (((r 2 + r j - 1 : ℕ) : ℝ) *
              cohortP (r 2) (r j) (pcGateA T z - pcGateF T z)
                (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; ring
      have hr : ENNReal.ofReal ((r j - 1 : ℕ) : ℝ) *
            (volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ 2)) *
              volume (orderPolytope (pcD T σ j)) *
              ENNReal.ofReal (cohortK (r 2) (r j) (pcGateA T z - pcGateF T z)
                (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z))) =
          volume (pcBlockK T σ k z) * volume (orderPolytope (pcD T σ 2)) *
            volume (orderPolytope (pcD T σ j)) *
            ENNReal.ofReal (((r j - 1 : ℕ) : ℝ) *
              cohortK (r 2) (r j) (pcGateA T z - pcGateF T z)
                (pcGateB T z - pcGateF T z) (pcGateU T z - pcGateF T z)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; ring
      rw [hl, hr]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hPrat) _
    rw [hprob_pin_j j, hprob_lt 2 j h2j]
    unfold polyProb
    have hV_pos := volume_orderPolytope_toReal_pos (Q := α)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hvol_ne _)) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _),
      ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at hreal
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hreal hV_pos.le
  have hunion : pinProb T (σ 2).1 ≤
      prob (fun L : LinExt α => ∃ d ∈ privateCohort T (σ 0).1, L.Before (σ 2).1 d) +
      prob (fun L : LinExt α => ∃ d ∈ privateCohort T (σ 1).1, L.Before (σ 2).1 d) := by
    let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
    unfold pinProb
    rw [prob_eq_sum_indicator, prob_eq_sum_indicator, prob_eq_sum_indicator, ← add_div,
      ← Finset.sum_add_distrib]
    have hpos : (0 : ℝ) < (Fintype.card (LinExt α) : ℝ) := by
      rw [← Nat.card_eq_fintype_card]; exact_mod_cast card_linExt_pos (α := α)
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun L _ => ?_) hpos.le
    by_cases hp : IsPinned T (σ 2).1 L
    · have ⟨d, hd, hbd⟩ := hp
      rcases hP.2.2.1 d hd with h0 | h2
      · have hdt : d < (σ 2).1 :=
          lt_of_mem_lowerDist_not_mem_omission hP.1 hd (σ 2).2 (by rw [h0]; simp)
        exact False.elim (lt_asymm (L.2 hdt) hbd)
      · obtain ⟨m, hm, _⟩ := hpriv_mem_unique d (Finset.mem_filter.2 ⟨hd, h2⟩)
        fin_cases m
        · have h0' : ∃ d ∈ privateCohort T (σ 0).1, L.Before (σ 2).1 d := ⟨d, hm, hbd⟩
          simp only [hp, h0', ↓reduceIte]
          split_ifs <;> norm_num
        · have h1' : ∃ d ∈ privateCohort T (σ 1).1, L.Before (σ 2).1 d := ⟨d, hm, hbd⟩
          simp only [hp, h1', ↓reduceIte]
          split_ifs <;> norm_num
        · exact False.elim (lt_asymm (L.2 (hpc_lt 2 d hm)) hbd)
    · simp only [hp, ↓reduceIte]
      split_ifs <;> norm_num
  have hp0_bound := hpin_bound 0 1 (by decide) (by decide) (by decide)
  have hp1_bound := hpin_bound 1 0 (by decide) (by decide) (by decide)
  have hne02 : (σ 0).1 ≠ (σ 2).1 := fun h => by
    have := σ.injective (Subtype.ext h); contradiction
  have hne12 : (σ 1).1 ≠ (σ 2).1 := fun h => by
    have := σ.injective (Subtype.ext h); contradiction
  have h20_le : prob (fun L : LinExt α => L.Before (σ 2).1 (σ 0).1) ≤ 1 / 3 := by
    have hs := prob_before_add (α := α) hne02
    linarith [hmaj 0 2 (by decide)]
  have h21_le : prob (fun L : LinExt α => L.Before (σ 2).1 (σ 1).1) ≤ 1 / 3 := by
    have hs := prob_before_add (α := α) hne12
    linarith [hmaj 1 2 (by decide)]
  have hp0_le : prob (fun L : LinExt α => ∃ d ∈ privateCohort T (σ 0).1, L.Before (σ 2).1 d) ≤
      1 / 15 := by
    have hden_pos : (0 : ℝ) < ((r 2 + r 0 - 1 : ℕ) : ℝ) := by
      have : 1 ≤ r 2 + r 0 - 1 := by have := hr_pos 2; have := hr_pos 0; omega
      exact_mod_cast this
    have hrat : 5 * ((r 0 - 1 : ℕ) : ℝ) ≤ ((r 2 + r 0 - 1 : ℕ) : ℝ) := by
      have hnat : 5 * (r 0 - 1) ≤ r 2 + r 0 - 1 := by have := hr_pos 0; omega
      exact_mod_cast hnat
    have hnn0 : 0 ≤ prob (fun L : LinExt α => L.Before (σ 2).1 (σ 0).1) := prob_nonneg _
    nlinarith
  have hp1_le : prob (fun L : LinExt α => ∃ d ∈ privateCohort T (σ 1).1, L.Before (σ 2).1 d) ≤
      1 / 9 := by
    have hden_pos : (0 : ℝ) < ((r 2 + r 1 - 1 : ℕ) : ℝ) := by
      have : 1 ≤ r 2 + r 1 - 1 := by have := hr_pos 2; have := hr_pos 1; omega
      exact_mod_cast this
    have hrat : 3 * ((r 1 - 1 : ℕ) : ℝ) ≤ ((r 2 + r 1 - 1 : ℕ) : ℝ) := by
      have hnat : 3 * (r 1 - 1) ≤ r 2 + r 1 - 1 := by have := hr_pos 1; omega
      exact_mod_cast hnat
    have hnn1 : 0 ≤ prob (fun L : LinExt α => L.Before (σ 2).1 (σ 1).1) := prob_nonneg _
    nlinarith
  linarith

end PrivateCohortsCommonGate

/-! ## Section 4: Split-Six Cross-Bias Identity and Sufficient Conditions for Balance -/

section SplitSixBalance

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- A cap-`(2, 2)` 6-label designated antichain `A ∪ B` is **split-six** if `A` and `B` are
disjoint 3-element subsets such that every lower distinguisher omits only elements of `A` and every
upper distinguisher omits only elements of `B`. -/
def IsSplitSix (A B : Finset α) : Prop :=
  Disjoint A B ∧ IsDesignatedAntichain (A ∪ B) ∧ A.card = 3 ∧ B.card = 3 ∧
  HasSideCaps (A ∪ B) 2 2 ∧
  (∀ d ∈ lowerDist (A ∪ B), omissionSet (A ∪ B) d ⊆ A) ∧
  (∀ u ∈ upperDist (A ∪ B), omissionSet (A ∪ B) u ⊆ B)

omit [DecidableEq α] in
/-- `OrderDual` preserves `HasStrictBalance`. -/
theorem hasStrictBalance_of_dual {T : Finset α}
    (h : HasStrictBalance (T.map OrderDual.toDual.toEmbedding)) : HasStrictBalance T := by
  obtain ⟨x', hx', y', hy', hne', h1, h2⟩ := h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hy'
  have hne : x ≠ y := fun h => hne' (congrArg OrderDual.toDual h)
  simp only [Equiv.coe_toEmbedding] at h1 h2
  rw [prob_before_dual] at h1 h2
  exact ⟨x, hx, y, hy, hne, h2, h1⟩

omit [DecidableEq α] in
/-- Under `OrderDual`, `lowerDist (T.map toDual)` corresponds to `upperDist T`. -/
theorem mem_lowerDist_dual {T : Finset α} {x : α} :
    OrderDual.toDual x ∈ lowerDist (T.map OrderDual.toDual.toEmbedding) ↔ x ∈ upperDist T := by
  simp only [mem_lowerDist, mem_upperDist, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hnot, t', ⟨t, ht, rfl⟩, hlt⟩
    exact ⟨fun hx => hnot ⟨x, hx, rfl⟩, t, ht, hlt⟩
  · rintro ⟨hnot, t, ht, hlt⟩
    exact ⟨fun ⟨y, hy, heq⟩ => hnot ((OrderDual.toDual.injective heq) ▸ hy),
      OrderDual.toDual t, ⟨t, ht, rfl⟩, hlt⟩

omit [DecidableEq α] in
/-- Under `OrderDual`, `upperDist (T.map toDual)` corresponds to `lowerDist T`. -/
theorem mem_upperDist_dual {T : Finset α} {x : α} :
    OrderDual.toDual x ∈ upperDist (T.map OrderDual.toDual.toEmbedding) ↔ x ∈ lowerDist T := by
  simp only [mem_upperDist, mem_lowerDist, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨hnot, t', ⟨t, ht, rfl⟩, hlt⟩
    exact ⟨fun hx => hnot ⟨x, hx, rfl⟩, t, ht, hlt⟩
  · rintro ⟨hnot, t, ht, hlt⟩
    exact ⟨fun ⟨y, hy, heq⟩ => hnot ((OrderDual.toDual.injective heq) ▸ hy),
      OrderDual.toDual t, ⟨t, ht, rfl⟩, hlt⟩

omit [Fintype α] [DecidableEq α] in
/-- Under `OrderDual`, `omissionSet` maps cleanly by `OrderDual.toDual`. -/
theorem omissionSet_dual {T : Finset α} (x : α) :
    omissionSet (T.map OrderDual.toDual.toEmbedding) (OrderDual.toDual x) =
      (omissionSet T x).map OrderDual.toDual.toEmbedding := by
  ext t'
  simp only [mem_omissionSet, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hi⟩; exact ⟨t, ⟨ht, hi.2, hi.1⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hi⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hi.2, hi.1⟩

omit [DecidableEq α] in
/-- Under `OrderDual`, lower pin probability equals upper pin probability. -/
theorem pinProb_dual_eq_upperPinProb (T : Finset α) (t : α) :
    pinProb (T.map OrderDual.toDual.toEmbedding) (OrderDual.toDual t) = upperPinProb T t := by
  unfold pinProb upperPinProb prob
  have h1 : Nat.card (LinExt αᵒᵈ) = Nat.card (LinExt α) :=
    (Nat.card_congr linExtDualEquiv).symm
  have h2 : Nat.card {L : LinExt αᵒᵈ //
        IsPinned (T.map OrderDual.toDual.toEmbedding) (OrderDual.toDual t) L} =
      Nat.card {L : LinExt α // IsUpperPinned T t L} := by
    refine (Nat.card_congr ?_).symm
    exact
      { toFun := fun x =>
          ⟨linExtDualEquiv x.1, by
            obtain ⟨u, hu, hbu⟩ := x.2
            exact ⟨OrderDual.toDual u, mem_lowerDist_dual.2 hu, by
              change Fin.rev (x.1.1 t) < Fin.rev (x.1.1 u)
              exact Fin.rev_lt_rev.2 hbu⟩⟩
        invFun := fun x =>
          ⟨linExtDualEquiv.symm x.1, by
            obtain ⟨d', hd', hbd⟩ := x.2
            exact ⟨OrderDual.ofDual d', mem_lowerDist_dual.1 (by simpa using hd'), by
              change Fin.rev (x.1.1 (OrderDual.toDual (OrderDual.ofDual d'))) <
                Fin.rev (x.1.1 (OrderDual.toDual t))
              exact Fin.rev_lt_rev.2 (show x.1.1 (OrderDual.toDual t) <
                x.1.1 (OrderDual.toDual (OrderDual.ofDual d')) by
                  rw [OrderDual.toDual_ofDual]; exact hbd)⟩⟩
        left_inv := fun L => Subtype.ext (linExtDualEquiv.symm_apply_apply L.1)
        right_inv := fun L => Subtype.ext (linExtDualEquiv.apply_symm_apply L.1) }
  rw [h1, h2]

omit [DecidableEq α] in
/-- Under `OrderDual`, baseline probability is preserved. -/
theorem baseline_prob_dual (T : Finset α) :
    prob (IsBaseline (T.map OrderDual.toDual.toEmbedding)) = prob (IsBaseline T) := by
  unfold prob
  have h1 : Nat.card (LinExt αᵒᵈ) = Nat.card (LinExt α) :=
    (Nat.card_congr linExtDualEquiv).symm
  have h2 : Nat.card {L : LinExt αᵒᵈ // IsBaseline (T.map OrderDual.toDual.toEmbedding) L} =
      Nat.card {L : LinExt α // IsBaseline T L} := by
    refine (Nat.card_congr ?_).symm
    exact
      { toFun := fun ⟨L, hlow, hup⟩ =>
          ⟨linExtDualEquiv L,
            fun d' hd' t' ht' => by
              obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ht'
              have hu : OrderDual.ofDual d' ∈ upperDist T :=
                mem_lowerDist_dual.1 (by simpa using hd')
              change Fin.rev (L.1 (OrderDual.ofDual d')) < Fin.rev (L.1 t)
              exact Fin.rev_lt_rev.2 (hup _ hu t ht),
            fun u' hu' t' ht' => by
              obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ht'
              have hd : OrderDual.ofDual u' ∈ lowerDist T :=
                mem_upperDist_dual.1 (by simpa using hu')
              change Fin.rev (L.1 t) < Fin.rev (L.1 (OrderDual.ofDual u'))
              exact Fin.rev_lt_rev.2 (hlow _ hd t ht)⟩
        invFun := fun ⟨L, hlow, hup⟩ =>
          ⟨linExtDualEquiv.symm L,
            fun d hd t ht => by
              have hu' : OrderDual.toDual d ∈ upperDist (T.map OrderDual.toDual.toEmbedding) :=
                mem_upperDist_dual.2 hd
              have ht' : OrderDual.toDual t ∈ T.map OrderDual.toDual.toEmbedding :=
                Finset.mem_map.2 ⟨t, ht, rfl⟩
              change Fin.rev (L.1 (OrderDual.toDual d)) < Fin.rev (L.1 (OrderDual.toDual t))
              exact Fin.rev_lt_rev.2 (hup _ hu' _ ht'),
            fun u hu t ht => by
              have hd' : OrderDual.toDual u ∈ lowerDist (T.map OrderDual.toDual.toEmbedding) :=
                mem_lowerDist_dual.2 hu
              have ht' : OrderDual.toDual t ∈ T.map OrderDual.toDual.toEmbedding :=
                Finset.mem_map.2 ⟨t, ht, rfl⟩
              change Fin.rev (L.1 (OrderDual.toDual t)) < Fin.rev (L.1 (OrderDual.toDual u))
              exact Fin.rev_lt_rev.2 (hlow _ hd' _ ht')⟩
        left_inv := fun L => Subtype.ext (linExtDualEquiv.symm_apply_apply L.1)
        right_inv := fun L => Subtype.ext (linExtDualEquiv.apply_symm_apply L.1) }
  rw [h1, h2]

theorem IsSplitSix.lowerDist_eq_left {A B : Finset α} (hS : IsSplitSix A B) :
    lowerDist A = lowerDist (A ∪ B) := by
  rcases hS with ⟨_, hAB, hAc, _, hcaps, hlowA, _⟩
  apply Finset.Subset.antisymm (lowerDist_subset_of_subset hAB Finset.subset_union_left)
  intro d hd
  have hd_notA : d ∉ A := fun h => (mem_lowerDist.1 hd).1 (Finset.mem_union_left _ h)
  have hlt_card : (omissionSet (A ∪ B) d).card < A.card := by
    have := hcaps.1 d hd; omega
  obtain ⟨a, haA, ha_not⟩ : ∃ a ∈ A, a ∉ omissionSet (A ∪ B) d := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card hall
    omega
  exact mem_lowerDist.2 ⟨hd_notA, a, haA,
    lt_of_mem_lowerDist_not_mem_omission hAB hd (Finset.mem_union_left _ haA) ha_not⟩

theorem IsSplitSix.upperDist_eq_left {A B : Finset α} (hS : IsSplitSix A B) :
    upperDist A = upperDist (A ∪ B) := by
  rcases hS with ⟨hdisj, hAB, hAc, _, _, _, hupB⟩
  apply Finset.Subset.antisymm (upperDist_subset_of_subset hAB Finset.subset_union_left)
  intro u hu
  have hu_notA : u ∉ A := fun h => (mem_upperDist.1 hu).1 (Finset.mem_union_left _ h)
  obtain ⟨a, haA⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
  have ha_not : a ∉ omissionSet (A ∪ B) u := fun h =>
    Finset.disjoint_left.1 hdisj haA (hupB u hu h)
  exact mem_upperDist.2 ⟨hu_notA, a, haA,
    lt_of_mem_upperDist_not_mem_omission hAB hu (Finset.mem_union_left _ haA) ha_not⟩

theorem IsSplitSix.upperDist_eq_right {A B : Finset α} (hS : IsSplitSix A B) :
    upperDist B = upperDist (A ∪ B) := by
  rcases hS with ⟨_, hAB, _, hBc, hcaps, _, _⟩
  apply Finset.Subset.antisymm (upperDist_subset_of_subset hAB Finset.subset_union_right)
  intro u hu
  have hu_notB : u ∉ B := fun h => (mem_upperDist.1 hu).1 (Finset.mem_union_right _ h)
  have hlt_card : (omissionSet (A ∪ B) u).card < B.card := by
    have := hcaps.2 u hu; omega
  obtain ⟨b, hbB, hb_not⟩ : ∃ b ∈ B, b ∉ omissionSet (A ∪ B) u := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card hall
    omega
  exact mem_upperDist.2 ⟨hu_notB, b, hbB,
    lt_of_mem_upperDist_not_mem_omission hAB hu (Finset.mem_union_right _ hbB) hb_not⟩

theorem IsSplitSix.lowerDist_lt_right {A B : Finset α} (hS : IsSplitSix A B)
    {d b : α} (hd : d ∈ lowerDist (A ∪ B)) (hb : b ∈ B) : d < b := by
  rcases hS with ⟨hdisj, hAB, _, _, _, hlowA, _⟩
  exact lt_of_mem_lowerDist_not_mem_omission hAB hd (Finset.mem_union_right _ hb)
    (fun h => Finset.disjoint_right.1 hdisj hb (hlowA d hd h))

theorem IsSplitSix.left_lt_upperDist {A B : Finset α} (hS : IsSplitSix A B)
    {a u : α} (ha : a ∈ A) (hu : u ∈ upperDist (A ∪ B)) : a < u := by
  rcases hS with ⟨hdisj, hAB, _, _, _, _, hupB⟩
  exact lt_of_mem_upperDist_not_mem_omission hAB hu (Finset.mem_union_left _ ha)
    (fun h => Finset.disjoint_left.1 hdisj ha (hupB u hu h))

/-- The lower side `A` of a split-six pair is a unilateral cap-two triple. -/
theorem IsSplitSix.isUnilateralTriple_left {A B : Finset α} (hS : IsSplitSix A B) :
    IsUnilateralTriple A := by
  rcases hS with ⟨hdisj, hAB, hAc, _, hcaps, _, hupB⟩
  refine ⟨hAB.subset Finset.subset_union_left, hAc,
    (hcaps.subset hAB Finset.subset_union_left).1, fun u hu => ?_⟩
  have huAB : u ∈ upperDist (A ∪ B) := upperDist_subset_of_subset hAB Finset.subset_union_left hu
  rw [omissionSet_subset_eq_inter (T := A ∪ B) Finset.subset_union_left]
  have hemp : omissionSet (A ∪ B) u ∩ A = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_inter] at hx
    exact Finset.disjoint_left.1 hdisj hx.2 (hupB u huAB hx.1)
  rw [hemp, Finset.card_empty]

/-- `OrderDual` maps `IsSplitSix A B` to `IsSplitSix (B.map toDual) (A.map toDual)`. -/
theorem IsSplitSix.dual {A B : Finset α} (hS : IsSplitSix A B) :
    IsSplitSix (B.map OrderDual.toDual.toEmbedding) (A.map OrderDual.toDual.toEmbedding) := by
  rcases hS with ⟨hdisj, hAB, hAc, hBc, hcaps, hlowA, hupB⟩
  have hunion : B.map OrderDual.toDual.toEmbedding ∪ A.map OrderDual.toDual.toEmbedding =
      (A ∪ B).map OrderDual.toDual.toEmbedding := by
    rw [Finset.union_comm, Finset.map_union]
  refine ⟨?_, ?_, by rw [Finset.card_map, hBc], by rw [Finset.card_map, hAc], ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxB hxA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hxB
    obtain ⟨a, ha, heq⟩ := Finset.mem_map.1 hxA
    have hab : a = b := OrderDual.toDual.injective heq
    exact Finset.disjoint_left.1 hdisj (hab ▸ ha) hb
  · rw [hunion]; exact isDesignatedAntichain_dual hAB
  · rw [hunion]; exact hasSideCaps_dual hcaps
  · intro d' hd'
    rw [hunion] at hd' ⊢
    have hu : OrderDual.ofDual d' ∈ upperDist (A ∪ B) :=
      mem_lowerDist_dual.1 (by simpa using hd')
    have hom : omissionSet ((A ∪ B).map OrderDual.toDual.toEmbedding) d' =
        (omissionSet (A ∪ B) (OrderDual.ofDual d')).map OrderDual.toDual.toEmbedding := by
      simpa using omissionSet_dual (T := A ∪ B) (OrderDual.ofDual d')
    rw [hom]
    exact Finset.map_subset_map.2 (hupB _ hu)
  · intro u' hu'
    rw [hunion] at hu' ⊢
    have hd : OrderDual.ofDual u' ∈ lowerDist (A ∪ B) :=
      mem_upperDist_dual.1 (by simpa using hu')
    have hom : omissionSet ((A ∪ B).map OrderDual.toDual.toEmbedding) u' =
        (omissionSet (A ∪ B) (OrderDual.ofDual u')).map OrderDual.toDual.toEmbedding := by
      simpa using omissionSet_dual (T := A ∪ B) (OrderDual.ofDual u')
    rw [hom]
    exact Finset.map_subset_map.2 (hlowA _ hd)

/-- The upper side `B` of a split-six pair is a unilateral cap-two triple in `αᵒᵈ`. -/
theorem IsSplitSix.isUnilateralTriple_right_dual {A B : Finset α} (hS : IsSplitSix A B) :
    IsUnilateralTriple (B.map OrderDual.toDual.toEmbedding) :=
  hS.dual.isUnilateralTriple_left

/-- **Exact Split-Six Cross-Bias Identity**: for `a ∈ A` and `b ∈ B`, swapping `a` and `b` is a
valid order-preserving involution on `{L | ¬ IsPinned A a L ∧ ¬ IsUpperPinned B b L}`, and any
lower pin of `a` or upper pin of `b` forces `L.Before a b`, yielding
`signedBias a b = prob (fun L => IsPinned A a L ∨ IsUpperPinned B b L)`. -/
theorem split_six_cross_bias_eq {A B : Finset α} (hS : IsSplitSix A B)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    signedBias a b = prob (fun L : LinExt α => IsPinned A a L ∨ IsUpperPinned B b L) := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
  have hab : a ≠ b := fun h => Finset.disjoint_left.1 hS.1 ha (h ▸ hb)
  have hAB := hS.2.1
  let Good (L : LinExt α) : Prop := ¬ IsPinned A a L ∧ ¬ IsUpperPinned B b L
  let sw : α ≃ α := Equiv.swap a b
  have hsw_mono : ∀ L : LinExt α, Good L → ∀ x y : α, x < y → L.1 (sw x) < L.1 (sw y) := by
    intro L ⟨hnpA, hnpB⟩ x y hxy
    by_cases hxa : x = a
    · rw [hxa] at hxy ⊢
      have hyAB : y ∉ A ∪ B := fun hy => hAB.not_le (Finset.mem_union_left _ ha) hy hxy.ne hxy.le
      have hyU : y ∈ upperDist (A ∪ B) :=
        mem_upperDist.2 ⟨hyAB, a, Finset.mem_union_left _ ha, hxy⟩
      have hya : y ≠ a := fun h => hyAB (h ▸ Finset.mem_union_left _ ha)
      have hyb : y ≠ b := fun h => hyAB (h ▸ Finset.mem_union_right _ hb)
      simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
      have hyUB : y ∈ upperDist B := hS.upperDist_eq_right ▸ hyU
      have hnb : ¬ L.Before y b := fun h => hnpB ⟨y, hyUB, h⟩
      exact (L.before_or_before hyb).resolve_left hnb
    · by_cases hxb : x = b
      · rw [hxb] at hxy ⊢
        have hyAB : y ∉ A ∪ B := fun hy => hAB.not_le (Finset.mem_union_right _ hb) hy hxy.ne hxy.le
        have hyU : y ∈ upperDist (A ∪ B) :=
          mem_upperDist.2 ⟨hyAB, b, Finset.mem_union_right _ hb, hxy⟩
        have hya : y ≠ a := fun h => hyAB (h ▸ Finset.mem_union_left _ ha)
        have hyb : y ≠ b := fun h => hyAB (h ▸ Finset.mem_union_right _ hb)
        simp only [sw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact L.2 (hS.left_lt_upperDist ha hyU)
      · by_cases hya : y = a
        · rw [hya] at hxy ⊢
          have hxAB : x ∉ A ∪ B :=
            fun hx => hAB.not_le hx (Finset.mem_union_left _ ha) hxy.ne hxy.le
          have hxD : x ∈ lowerDist (A ∪ B) :=
            mem_lowerDist.2 ⟨hxAB, a, Finset.mem_union_left _ ha, hxy⟩
          simp only [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_left]
          exact L.2 (hS.lowerDist_lt_right hxD hb)
        · by_cases hyb : y = b
          · rw [hyb] at hxy ⊢
            have hxAB : x ∉ A ∪ B :=
              fun hx => hAB.not_le hx (Finset.mem_union_right _ hb) hxy.ne hxy.le
            have hxD : x ∈ lowerDist (A ∪ B) :=
              mem_lowerDist.2 ⟨hxAB, b, Finset.mem_union_right _ hb, hxy⟩
            simp only [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_right]
            have hxDA : x ∈ lowerDist A := hS.lowerDist_eq_left ▸ hxD
            have hnb : ¬ L.Before a x := fun h => hnpA ⟨x, hxDA, h⟩
            exact (L.before_or_before hxa).resolve_right hnb
          · simp only [sw, Equiv.swap_apply_of_ne_of_ne hxa hxb,
              Equiv.swap_apply_of_ne_of_ne hya hyb]
            exact L.2 hxy
  have hflip_good : ∀ (L : LinExt α) (hG : Good L),
      Good ⟨sw.trans L.1, hsw_mono L hG⟩ := by
    intro L hG
    constructor
    · rintro ⟨d, hd, hbd⟩
      have hdAB : d ∈ lowerDist (A ∪ B) := hS.lowerDist_eq_left ▸ hd
      have hda : d ≠ a := fun h => (mem_lowerDist.1 hdAB).1 (h ▸ Finset.mem_union_left _ ha)
      have hdb : d ≠ b := fun h => (mem_lowerDist.1 hdAB).1 (h ▸ Finset.mem_union_right _ hb)
      have hbd' : L.Before b d := by
        simpa [LinExt.Before, sw, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hda hdb] using hbd
      exact lt_asymm (L.2 (hS.lowerDist_lt_right hdAB hb)) hbd'
    · rintro ⟨u, hu, hbu⟩
      have huAB : u ∈ upperDist (A ∪ B) := hS.upperDist_eq_right ▸ hu
      have hua : u ≠ a := fun h => (mem_upperDist.1 huAB).1 (h ▸ Finset.mem_union_left _ ha)
      have hub : u ≠ b := fun h => (mem_upperDist.1 huAB).1 (h ▸ Finset.mem_union_right _ hb)
      have hbu' : L.Before u a := by
        simpa [LinExt.Before, sw, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hua hub] using hbu
      exact lt_asymm (L.2 (hS.left_lt_upperDist ha huAB)) hbu'
  let eGood : {L : LinExt α // Good L ∧ L.Before a b} ≃
      {L : LinExt α // Good L ∧ L.Before b a} :=
    { toFun := fun ⟨L, hG, hlt⟩ =>
        ⟨⟨sw.trans L.1, hsw_mono L hG⟩, hflip_good L hG, by
          simpa [LinExt.Before, sw] using hlt⟩
      invFun := fun ⟨L, hG, hlt⟩ =>
        ⟨⟨sw.trans L.1, hsw_mono L hG⟩, hflip_good L hG, by
          simpa [LinExt.Before, sw] using hlt⟩
      left_inv := fun ⟨L, _, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; simp [sw]
      right_inv := fun ⟨L, _, _⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x; simp [sw] }
  have hgood_zero : ∑ L : LinExt α, (if Good L then signOf L a b else 0) = 0 := by
    have hcard := Nat.card_congr eGood
    have h1 : (∑ L : LinExt α, if Good L ∧ L.Before a b then (1 : ℝ) else 0) =
        (Nat.card {L : LinExt α // Good L ∧ L.Before a b} : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
    have h2 : (∑ L : LinExt α, if Good L ∧ L.Before b a then (1 : ℝ) else 0) =
        (Nat.card {L : LinExt α // Good L ∧ L.Before b a} : ℝ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
    have hdiff : ∑ L : LinExt α, (if Good L then signOf L a b else 0) =
        (∑ L : LinExt α, if Good L ∧ L.Before a b then (1 : ℝ) else 0) -
        (∑ L : LinExt α, if Good L ∧ L.Before b a then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L _ => ?_
      unfold signOf
      by_cases hG : Good L
      · by_cases hlt : L.Before a b
        · have hba : ¬ L.Before b a := L.before_asymm hlt
          simp [hG, hlt, hba]
        · have hba : L.Before b a := (L.before_or_before hab).resolve_left hlt
          simp [hG, hlt, hba]
      · simp [hG]
    rw [hdiff, h1, h2, hcard, sub_self]
  have hpin_before : ∀ L : LinExt α, IsPinned A a L ∨ IsUpperPinned B b L → L.Before a b := by
    intro L hp
    rcases hp with ⟨d, hd, had⟩ | ⟨u, hu, hub⟩
    · exact L.before_trans had (L.2 (hS.lowerDist_lt_right (hS.lowerDist_eq_left ▸ hd) hb))
    · exact L.before_trans (L.2 (hS.left_lt_upperDist ha (hS.upperDist_eq_right ▸ hu))) hub
  rw [signedBias_eq_avg_sign hab, prob_eq_sum_indicator]
  congr 1
  have hsplit : ∑ L : LinExt α, signOf L a b =
      (∑ L : LinExt α, if Good L then signOf L a b else 0) +
      (∑ L : LinExt α, if Good L then 0 else signOf L a b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun L _ => by split_ifs <;> ring
  rw [hsplit, hgood_zero, zero_add]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hpin : IsPinned A a L ∨ IsUpperPinned B b L
  · have hnotG : ¬ Good L := by
      intro ⟨h1, h2⟩; rcases hpin with h | h; exact h1 h; exact h2 h
    simp [hnotG, hpin, signOf, hpin_before L hpin]
  · have hG : Good L := by
      refine ⟨fun h => hpin (Or.inl h), fun h => hpin (Or.inr h)⟩
    simp [hG, hpin]

/-- **Split-Six Cross-Bias Union Bound**: for `a ∈ A` and `b ∈ B`,
`|signedBias a b| ≤ pinProb A a + upperPinProb B b`. -/
theorem split_six_cross_bias_le {A B : Finset α} (hS : IsSplitSix A B)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    |signedBias a b| ≤ pinProb A a + upperPinProb B b := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite (LinExt α)
  rw [split_six_cross_bias_eq hS ha hb, abs_of_nonneg (prob_nonneg _)]
  unfold pinProb upperPinProb
  rw [prob_eq_sum_indicator, prob_eq_sum_indicator, prob_eq_sum_indicator, ← add_div,
    ← Finset.sum_add_distrib]
  have hpos : (0 : ℝ) < (Fintype.card (LinExt α) : ℝ) := by
    rw [← Nat.card_eq_fintype_card]; exact_mod_cast card_linExt_pos (α := α)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun L _ => ?_) hpos.le
  by_cases h1 : IsPinned A a L <;> by_cases h2 : IsUpperPinned B b L <;> simp [h1, h2]

/-- A quantitative cross comparison, with no independence assumption on the two pins. -/
theorem split_six_cross_margin {A B : Finset α} (hS : IsSplitSix A B)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B) {m : ℝ}
    (hlt : pinProb A a + upperPinProb B b < 1 - 2 * m) :
    m < prob (fun L : LinExt α => L.Before a b) ∧
    m < prob (fun L : LinExt α => L.Before b a) := by
  have hne : a ≠ b := fun h => Finset.disjoint_left.1 hS.1 ha (h ▸ hb)
  have habs := abs_lt.1 (lt_of_le_of_lt (split_six_cross_bias_le hS ha hb) hlt)
  rw [(prob_before_of_signedBias hne).1, (prob_before_of_signedBias hne).2]
  constructor <;> linarith

private lemma split_six_strictBalance_of_pin_sum_lt_third {A B : Finset α} (hS : IsSplitSix A B)
    {a b : α} (ha : a ∈ A) (hb : b ∈ B)
    (hlt : pinProb A a + upperPinProb B b < 1 / 3) :
    HasStrictBalance (A ∪ B) := by
  have hne : a ≠ b := fun h => Finset.disjoint_left.1 hS.1 ha (h ▸ hb)
  obtain ⟨h₁,h₂⟩ := split_six_cross_margin hS ha hb (m := 1/3) (by linarith)
  exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_right _ hb, hne, h₁, h₂⟩

/-- The stronger cross margin holds when neither triple has a strict internal pair. -/
theorem split_six_pair_free_cross {A B : Finset α} (hS : IsSplitSix A B)
    (hsoleA : ∀ d₁ ∈ lowerDist A, ∀ d₂ ∈ lowerDist A,
      (omissionSet A d₁).card = 2 → (omissionSet A d₂).card = 2 →
      omissionSet A d₁ = omissionSet A d₂)
    (hsoleB : ∀ u₁ ∈ upperDist B, ∀ u₂ ∈ upperDist B,
      (omissionSet B u₁).card = 2 → (omissionSet B u₂).card = 2 →
      omissionSet B u₁ = omissionSet B u₂)
    (hA : ¬ HasStrictBalance A) (hB : ¬ HasStrictBalance B) :
    ∃ a ∈ A, ∃ b ∈ B,
      3 / 8 < prob (fun L : LinExt α => L.Before a b) ∧
      3 / 8 < prob (fun L : LinExt α => L.Before b a) := by
  have hUA := hS.isUnilateralTriple_left
  have hUB := hS.isUnilateralTriple_right_dual
  obtain ⟨σA, hmajA⟩ := exists_unilateral_canonical_order hUA hA
  have hnbB' : ¬ HasStrictBalance (B.map OrderDual.toDual.toEmbedding) :=
    fun h => hB (hasStrictBalance_of_dual h)
  obtain ⟨σB, hmajB⟩ := exists_unilateral_canonical_order hUB hnbB'
  have hsoleB' : ∀ d₁ ∈ lowerDist (B.map OrderDual.toDual.toEmbedding),
      ∀ d₂ ∈ lowerDist (B.map OrderDual.toDual.toEmbedding),
      (omissionSet (B.map OrderDual.toDual.toEmbedding) d₁).card = 2 →
      (omissionSet (B.map OrderDual.toDual.toEmbedding) d₂).card = 2 →
      omissionSet (B.map OrderDual.toDual.toEmbedding) d₁ =
        omissionSet (B.map OrderDual.toDual.toEmbedding) d₂ := by
    intro d₁ hd₁ d₂ hd₂ hc₁ hc₂
    have hu₁ : OrderDual.ofDual d₁ ∈ upperDist B :=
      mem_lowerDist_dual.1 (by simpa using hd₁)
    have hu₂ : OrderDual.ofDual d₂ ∈ upperDist B :=
      mem_lowerDist_dual.1 (by simpa using hd₂)
    have hom₁ : omissionSet (B.map OrderDual.toDual.toEmbedding) d₁ =
        (omissionSet B (OrderDual.ofDual d₁)).map OrderDual.toDual.toEmbedding := by
      simpa using omissionSet_dual (T := B) (OrderDual.ofDual d₁)
    have hom₂ : omissionSet (B.map OrderDual.toDual.toEmbedding) d₂ =
        (omissionSet B (OrderDual.ofDual d₂)).map OrderDual.toDual.toEmbedding := by
      simpa using omissionSet_dual (T := B) (OrderDual.ofDual d₂)
    rw [hom₁, Finset.card_map] at hc₁
    rw [hom₂, Finset.card_map] at hc₂
    rw [hom₁, hom₂, hsoleB _ hu₁ _ hu₂ hc₁ hc₂]
  have hpfA := sole_pair_is_01 hUA σA hmajA hsoleA
  have hpfB := sole_pair_is_01 hUB σB hmajB hsoleB'
  have hpinA : pinProb A (σA 2).1 < 1 / 8 :=
    unilateral_pair_free_pin_lt_eighth hUA σA hmajA
      (fun d hd => (hpfA d hd).1) (fun d hd => (hpfA d hd).2)
  have hpinB' : pinProb (B.map OrderDual.toDual.toEmbedding) (σB 2).1 < 1 / 8 :=
    unilateral_pair_free_pin_lt_eighth hUB σB hmajB
      (fun d hd => (hpfB d hd).1) (fun d hd => (hpfB d hd).2)
  obtain ⟨b, hbB, hb_eq⟩ := Finset.mem_map.1 (σB 2).2
  have hpinB : upperPinProb B b < 1 / 8 := by
    rw [← pinProb_dual_eq_upperPinProb B b]
    have heq : OrderDual.toDual b = (σB 2).1 := hb_eq
    rwa [heq]
  exact ⟨_, (σA 2).2, b, hbB, split_six_cross_margin hS (σA 2).2 hbB (by linarith)⟩

/-- **Split-Six Pair-Free Balance Theorem** (`balance-unilateral-triple-pin-bound.md`):
if a split-six antichain `A ∪ B` has at most one size-2 omission type on the lower side and at most
one size-2 omission type on the upper side, then `HasStrictBalance (A ∪ B)` holds unconditionally
(and if neither side is internally balanced, the central cross pair has margin `> 3 / 8`). -/
theorem split_six_pair_free_balance {A B : Finset α} (hS : IsSplitSix A B)
    (hsoleA : ∀ d₁ ∈ lowerDist A, ∀ d₂ ∈ lowerDist A,
      (omissionSet A d₁).card = 2 → (omissionSet A d₂).card = 2 →
      omissionSet A d₁ = omissionSet A d₂)
    (hsoleB : ∀ u₁ ∈ upperDist B, ∀ u₂ ∈ upperDist B,
      (omissionSet B u₁).card = 2 → (omissionSet B u₂).card = 2 →
      omissionSet B u₁ = omissionSet B u₂) :
    HasStrictBalance (A ∪ B) := by
  by_cases hA : HasStrictBalance A
  · exact hA.mono Finset.subset_union_left
  · by_cases hB : HasStrictBalance B
    · exact hB.mono Finset.subset_union_right
    · obtain ⟨a, ha, b, hb, h₁, h₂⟩ := split_six_pair_free_cross hS hsoleA hsoleB hA hB
      have hne : a ≠ b := fun h => Finset.disjoint_left.1 hS.1 ha (h ▸ hb)
      exact ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_right _ hb, hne,
        by linarith, by linarith⟩

/-- Any one lower pin small enough to fit the opposite triple's deficit suffices,
even when several pair types occur on both sides. -/
theorem split_six_small_pin_balance_left {A B : Finset α} (hS : IsSplitSix A B)
    {a : α} (ha : a ∈ A) (hpin : pinProb A a ≤ 29 * prob (IsBaseline B) / 120) :
    HasStrictBalance (A ∪ B) := by
  by_cases hB : HasStrictBalance B
  · exact hB.mono Finset.subset_union_right
  have hUB := hS.isUnilateralTriple_right_dual
  obtain ⟨σ, hmaj⟩ := exists_unilateral_canonical_order hUB
    (fun h => hB (hasStrictBalance_of_dual h))
  have hq := unilateral_pin_deficit_29_120 hUB σ hmaj
  obtain ⟨b, hb, heq⟩ := Finset.mem_map.1 (σ 2).2
  have he : OrderDual.toDual b = (σ 2).1 := heq
  rw [← he, pinProb_dual_eq_upperPinProb, baseline_prob_dual] at hq
  exact split_six_strictBalance_of_pin_sum_lt_third hS ha hb (by linarith)

/-- Upper-pin form of the deficit criterion. -/
theorem split_six_small_pin_balance_right {A B : Finset α} (hS : IsSplitSix A B)
    {b : α} (hb : b ∈ B) (hpin : upperPinProb B b ≤ 29 * prob (IsBaseline A) / 120) :
    HasStrictBalance (A ∪ B) := by
  apply hasStrictBalance_of_dual
  rw [Finset.union_comm, Finset.map_union]
  apply split_six_small_pin_balance_left hS.dual (Finset.mem_map.2 ⟨b, hb, rfl⟩)
  change pinProb (B.map OrderDual.toDual.toEmbedding) (OrderDual.toDual b) ≤ _
  rwa [pinProb_dual_eq_upperPinProb, baseline_prob_dual]

/-- **Split-Six Unomitted-Label Balance Theorem (Left)** (`balance-unilateral-pin-third.md`):
if a split-six antichain `A ∪ B` has a label `a ∈ A` that is never omitted by any lower
distinguisher (e.g., an unpaired label in a sole-pair lower side), then `HasStrictBalance (A ∪ B)`
holds for ANY unrestricted cap-2 upper side `B`. -/
theorem split_six_unomitted_left_balance {A B : Finset α} (hS : IsSplitSix A B)
    {a : α} (ha : a ∈ A) (hunom : ∀ d ∈ lowerDist A, a ∉ omissionSet A d) :
    HasStrictBalance (A ∪ B) := by
  have hUA := hS.isUnilateralTriple_left
  have hpinA : pinProb A a = 0 := by
    unfold pinProb prob
    have hemp : IsEmpty {L : LinExt α // IsPinned A a L} := by
      refine ⟨fun ⟨L, d, hd, had⟩ => ?_⟩
      have hlt : d < a := lt_of_mem_lowerDist_not_mem_omission hUA.1 hd ha (hunom d hd)
      exact lt_asymm (L.2 hlt) had
    have hzero : Nat.card {L : LinExt α // IsPinned A a L} = 0 :=
      Nat.card_eq_zero.2 (Or.inl hemp)
    rw [hzero]; simp
  apply split_six_small_pin_balance_left hS ha
  rw [hpinA]
  exact div_nonneg (mul_nonneg (by norm_num) (prob_nonneg _)) (by norm_num)

/-- **Split-Six Unomitted-Label Balance Theorem (Right)** (dual of
`split_six_unomitted_left_balance`). -/
theorem split_six_unomitted_right_balance {A B : Finset α} (hS : IsSplitSix A B)
    {b : α} (hb : b ∈ B) (hunom : ∀ u ∈ upperDist B, b ∉ omissionSet B u) :
    HasStrictBalance (A ∪ B) := by
  have hunion : B.map OrderDual.toDual.toEmbedding ∪ A.map OrderDual.toDual.toEmbedding =
      (A ∪ B).map OrderDual.toDual.toEmbedding := by
    rw [Finset.union_comm, Finset.map_union]
  apply hasStrictBalance_of_dual
  rw [← hunion]
  refine split_six_unomitted_left_balance hS.dual (Finset.mem_map.2 ⟨b, hb, rfl⟩) ?_
  intro d' hd' hmem
  have hu : OrderDual.ofDual d' ∈ upperDist B := mem_lowerDist_dual.1 (by simpa using hd')
  have hom : omissionSet (B.map OrderDual.toDual.toEmbedding) d' =
      (omissionSet B (OrderDual.ofDual d')).map OrderDual.toDual.toEmbedding := by
    simpa using omissionSet_dual (T := B) (OrderDual.ofDual d')
  rw [hom, Finset.mem_map] at hmem
  obtain ⟨x, hx, heq⟩ := hmem
  exact hunom _ hu ((OrderDual.toDual.injective heq) ▸ hx)

/-- **Split-Six Mixed Medium-Baseline Balance Theorem (`M ≤ 21`, Left)**
(`balance-unilateral-pin-medium.md`): if `A` has at most one size-2 lower omission type and
`2 / 7 ≤ prob (IsBaseline B)` (`M_B ≤ 21`), then `HasStrictBalance (A ∪ B)`. -/
theorem split_six_mixed_medium_balance_left {A B : Finset α} (hS : IsSplitSix A B)
    (hsoleA : ∀ d₁ ∈ lowerDist A, ∀ d₂ ∈ lowerDist A,
      (omissionSet A d₁).card = 2 → (omissionSet A d₂).card = 2 →
      omissionSet A d₁ = omissionSet A d₂)
    (hbetaB : (2 : ℝ) / 7 ≤ prob (IsBaseline B)) :
    HasStrictBalance (A ∪ B) := by
  by_cases hA : HasStrictBalance A
  · exact hA.mono Finset.subset_union_left
  · by_cases hB : HasStrictBalance B
    · exact hB.mono Finset.subset_union_right
    · have hUA := hS.isUnilateralTriple_left
      have hUB := hS.isUnilateralTriple_right_dual
      obtain ⟨σA, hmajA⟩ := exists_unilateral_canonical_order hUA hA
      have hnbB' : ¬ HasStrictBalance (B.map OrderDual.toDual.toEmbedding) :=
        fun h => hB (hasStrictBalance_of_dual h)
      obtain ⟨σB, hmajB⟩ := exists_unilateral_canonical_order hUB hnbB'
      have hpfA := sole_pair_is_01 hUA σA hmajA hsoleA
      have hpinA : pinProb A (σA 2).1 < 1 / 8 :=
        unilateral_pair_free_pin_lt_eighth hUA σA hmajA
          (fun d hd => (hpfA d hd).1) (fun d hd => (hpfA d hd).2)
      have hbetaB' : (2 : ℝ) / 7 ≤ prob (IsBaseline (B.map OrderDual.toDual.toEmbedding)) := by
        rwa [baseline_prob_dual]
      have hpinB' := unilateral_pin_medium_M21 hUB σB hmajB hbetaB'
      obtain ⟨b, hbB, hb_eq⟩ := Finset.mem_map.1 (σB 2).2
      have hpinB : upperPinProb B b ≤ 9 / 44 := by
        rw [← pinProb_dual_eq_upperPinProb B b]
        have heq : OrderDual.toDual b = (σB 2).1 := hb_eq
        rwa [heq]
      exact split_six_strictBalance_of_pin_sum_lt_third hS (σA 2).2 hbB (by linarith)

/-- **Split-Six Mixed Medium-Baseline Balance Theorem (`M ≤ 21`, Right)** (dual). -/
theorem split_six_mixed_medium_balance_right {A B : Finset α} (hS : IsSplitSix A B)
    (hsoleB : ∀ u₁ ∈ upperDist B, ∀ u₂ ∈ upperDist B,
      (omissionSet B u₁).card = 2 → (omissionSet B u₂).card = 2 →
      omissionSet B u₁ = omissionSet B u₂)
    (hbetaA : (2 : ℝ) / 7 ≤ prob (IsBaseline A)) :
    HasStrictBalance (A ∪ B) := by
  have hunion : B.map OrderDual.toDual.toEmbedding ∪ A.map OrderDual.toDual.toEmbedding =
      (A ∪ B).map OrderDual.toDual.toEmbedding := by
    rw [Finset.union_comm, Finset.map_union]
  apply hasStrictBalance_of_dual
  rw [← hunion]
  refine split_six_mixed_medium_balance_left hS.dual ?_ (by rwa [baseline_prob_dual])
  intro d₁ hd₁ d₂ hd₂ hc₁ hc₂
  have hu₁ : OrderDual.ofDual d₁ ∈ upperDist B := mem_lowerDist_dual.1 (by simpa using hd₁)
  have hu₂ : OrderDual.ofDual d₂ ∈ upperDist B := mem_lowerDist_dual.1 (by simpa using hd₂)
  have hom₁ : omissionSet (B.map OrderDual.toDual.toEmbedding) d₁ =
      (omissionSet B (OrderDual.ofDual d₁)).map OrderDual.toDual.toEmbedding := by
    simpa using omissionSet_dual (T := B) (OrderDual.ofDual d₁)
  have hom₂ : omissionSet (B.map OrderDual.toDual.toEmbedding) d₂ =
      (omissionSet B (OrderDual.ofDual d₂)).map OrderDual.toDual.toEmbedding := by
    simpa using omissionSet_dual (T := B) (OrderDual.ofDual d₂)
  rw [hom₁, Finset.card_map] at hc₁
  rw [hom₂, Finset.card_map] at hc₂
  rw [hom₁, hom₂, hsoleB _ hu₁ _ hu₂ hc₁ hc₂]

/-- **Split-Six Mixed High-`M` Balance Theorem (`M ≥ 2500`, Left)**
(`balance-mixed-high-M-and-private-cohorts.md` §1): if `A` has at most one size-2 lower omission
type and `prob (IsBaseline B) ≤ 3 / 1250` (`M_B ≥ 2500`), then `HasStrictBalance (A ∪ B)`. -/
theorem split_six_mixed_high_M_balance_left {A B : Finset α} (hS : IsSplitSix A B)
    (hsoleA : ∀ d₁ ∈ lowerDist A, ∀ d₂ ∈ lowerDist A,
      (omissionSet A d₁).card = 2 → (omissionSet A d₂).card = 2 →
      omissionSet A d₁ = omissionSet A d₂)
    (hbetaB : prob (IsBaseline B) ≤ 3 / 1250) :
    HasStrictBalance (A ∪ B) := by
  by_cases hA : HasStrictBalance A
  · exact hA.mono Finset.subset_union_left
  · by_cases hB : HasStrictBalance B
    · exact hB.mono Finset.subset_union_right
    · have hUA := hS.isUnilateralTriple_left
      have hUB := hS.isUnilateralTriple_right_dual
      obtain ⟨σA, hmajA⟩ := exists_unilateral_canonical_order hUA hA
      have hnbB' : ¬ HasStrictBalance (B.map OrderDual.toDual.toEmbedding) :=
        fun h => hB (hasStrictBalance_of_dual h)
      obtain ⟨σB, hmajB⟩ := exists_unilateral_canonical_order hUB hnbB'
      have hpfA := sole_pair_is_01 hUA σA hmajA hsoleA
      have hpinA : pinProb A (σA 2).1 < 1 / 8 :=
        unilateral_pair_free_pin_lt_eighth hUA σA hmajA
          (fun d hd => (hpfA d hd).1) (fun d hd => (hpfA d hd).2)
      have hbetaB' : prob (IsBaseline (B.map OrderDual.toDual.toEmbedding)) ≤ 3 / 1250 := by
        rwa [baseline_prob_dual]
      have hpinB' := unilateral_pin_high_M2500 hUB σB hmajB hbetaB'
      obtain ⟨b, hbB, hb_eq⟩ := Finset.mem_map.1 (σB 2).2
      have hpinB : upperPinProb B b < 5 / 24 := by
        rw [← pinProb_dual_eq_upperPinProb B b]
        have heq : OrderDual.toDual b = (σB 2).1 := hb_eq
        rwa [heq]
      exact split_six_strictBalance_of_pin_sum_lt_third hS (σA 2).2 hbB (by linarith)

/-- **Split-Six Mixed High-`M` Balance Theorem (`M ≥ 2500`, Right)** (dual). -/
theorem split_six_mixed_high_M_balance_right {A B : Finset α} (hS : IsSplitSix A B)
    (hsoleB : ∀ u₁ ∈ upperDist B, ∀ u₂ ∈ upperDist B,
      (omissionSet B u₁).card = 2 → (omissionSet B u₂).card = 2 →
      omissionSet B u₁ = omissionSet B u₂)
    (hbetaA : prob (IsBaseline A) ≤ 3 / 1250) :
    HasStrictBalance (A ∪ B) := by
  have hunion : B.map OrderDual.toDual.toEmbedding ∪ A.map OrderDual.toDual.toEmbedding =
      (A ∪ B).map OrderDual.toDual.toEmbedding := by
    rw [Finset.union_comm, Finset.map_union]
  apply hasStrictBalance_of_dual
  rw [← hunion]
  refine split_six_mixed_high_M_balance_left hS.dual ?_ (by rwa [baseline_prob_dual])
  intro d₁ hd₁ d₂ hd₂ hc₁ hc₂
  have hu₁ : OrderDual.ofDual d₁ ∈ upperDist B := mem_lowerDist_dual.1 (by simpa using hd₁)
  have hu₂ : OrderDual.ofDual d₂ ∈ upperDist B := mem_lowerDist_dual.1 (by simpa using hd₂)
  have hom₁ : omissionSet (B.map OrderDual.toDual.toEmbedding) d₁ =
      (omissionSet B (OrderDual.ofDual d₁)).map OrderDual.toDual.toEmbedding := by
    simpa using omissionSet_dual (T := B) (OrderDual.ofDual d₁)
  have hom₂ : omissionSet (B.map OrderDual.toDual.toEmbedding) d₂ =
      (omissionSet B (OrderDual.ofDual d₂)).map OrderDual.toDual.toEmbedding := by
    simpa using omissionSet_dual (T := B) (OrderDual.ofDual d₂)
  rw [hom₁, Finset.card_map] at hc₁
  rw [hom₂, Finset.card_map] at hc₂
  rw [hom₁, hom₂, hsoleB _ hu₁ _ hu₂ hc₁ hc₂]

/-- **Split-Six Both-High-`M` Balance Theorem (`M_A, M_B ≥ 2^24`)**
(`balance-unilateral-pin-asymptotic.md`): if both sides of a split-six antichain have small
baseline probability (`≤ 6 / 2^24`), then `HasStrictBalance (A ∪ B)`. -/
theorem split_six_both_high_M_balance {A B : Finset α} (hS : IsSplitSix A B)
    (hbetaA : prob (IsBaseline A) ≤ 6 / (2 : ℝ) ^ 24)
    (hbetaB : prob (IsBaseline B) ≤ 6 / (2 : ℝ) ^ 24) :
    HasStrictBalance (A ∪ B) := by
  by_cases hA : HasStrictBalance A
  · exact hA.mono Finset.subset_union_left
  · by_cases hB : HasStrictBalance B
    · exact hB.mono Finset.subset_union_right
    · have hUA := hS.isUnilateralTriple_left
      have hUB := hS.isUnilateralTriple_right_dual
      obtain ⟨σA, hmajA⟩ := exists_unilateral_canonical_order hUA hA
      have hnbB' : ¬ HasStrictBalance (B.map OrderDual.toDual.toEmbedding) :=
        fun h => hB (hasStrictBalance_of_dual h)
      obtain ⟨σB, hmajB⟩ := exists_unilateral_canonical_order hUB hnbB'
      have hpinA := unilateral_pin_high_M_2pow24 hUA σA hmajA hbetaA
      have hbetaB' : prob (IsBaseline (B.map OrderDual.toDual.toEmbedding)) ≤ 6 / (2 : ℝ) ^ 24 := by
        rwa [baseline_prob_dual]
      have hpinB' := unilateral_pin_high_M_2pow24 hUB σB hmajB hbetaB'
      obtain ⟨b, hbB, hb_eq⟩ := Finset.mem_map.1 (σB 2).2
      have hpinB : upperPinProb B b < 1 / 6 := by
        rw [← pinProb_dual_eq_upperPinProb B b]
        have heq : OrderDual.toDual b = (σB 2).1 := hb_eq
        rwa [heq]
      exact split_six_strictBalance_of_pin_sum_lt_third hS (σA 2).2 hbB (by linarith)

/-- **Split-Six Mixed Private-Cohort Common-Gate Balance Theorem (Left)**
(`balance-mixed-high-M-and-private-cohorts.md` §2): if `A` has at most one size-2 lower omission
type and `B` (in `αᵒᵈ`) satisfies `HasPrivateCohortsCommonGate`, then `HasStrictBalance (A ∪ B)`. -/
theorem split_six_mixed_private_cohort_balance_left {A B : Finset α} (hS : IsSplitSix A B)
    (hsoleA : ∀ d₁ ∈ lowerDist A, ∀ d₂ ∈ lowerDist A,
      (omissionSet A d₁).card = 2 → (omissionSet A d₂).card = 2 →
      omissionSet A d₁ = omissionSet A d₂)
    (hprivB : HasPrivateCohortsCommonGate (B.map OrderDual.toDual.toEmbedding)) :
    HasStrictBalance (A ∪ B) := by
  by_cases hA : HasStrictBalance A
  · exact hA.mono Finset.subset_union_left
  · by_cases hB : HasStrictBalance B
    · exact hB.mono Finset.subset_union_right
    · have hUA := hS.isUnilateralTriple_left
      have hUB := hS.isUnilateralTriple_right_dual
      obtain ⟨σA, hmajA⟩ := exists_unilateral_canonical_order hUA hA
      have hnbB' : ¬ HasStrictBalance (B.map OrderDual.toDual.toEmbedding) :=
        fun h => hB (hasStrictBalance_of_dual h)
      obtain ⟨σB, hmajB⟩ := exists_unilateral_canonical_order hUB hnbB'
      have hpfA := sole_pair_is_01 hUA σA hmajA hsoleA
      have hpinA : pinProb A (σA 2).1 < 1 / 8 :=
        unilateral_pair_free_pin_lt_eighth hUA σA hmajA
          (fun d hd => (hpfA d hd).1) (fun d hd => (hpfA d hd).2)
      have hpinB' := private_cohort_common_gate_pin_le hprivB σB hmajB
      obtain ⟨b, hbB, hb_eq⟩ := Finset.mem_map.1 (σB 2).2
      have hpinB : upperPinProb B b ≤ 8 / 45 := by
        rw [← pinProb_dual_eq_upperPinProb B b]
        have heq : OrderDual.toDual b = (σB 2).1 := hb_eq
        rwa [heq]
      exact split_six_strictBalance_of_pin_sum_lt_third hS (σA 2).2 hbB (by linarith)

/-- **Split-Six Mixed Private-Cohort Common-Gate Balance Theorem (Right)** (dual). -/
theorem split_six_mixed_private_cohort_balance_right {A B : Finset α} (hS : IsSplitSix A B)
    (hsoleB : ∀ u₁ ∈ upperDist B, ∀ u₂ ∈ upperDist B,
      (omissionSet B u₁).card = 2 → (omissionSet B u₂).card = 2 →
      omissionSet B u₁ = omissionSet B u₂)
    (hprivA : HasPrivateCohortsCommonGate A) :
    HasStrictBalance (A ∪ B) := by
  by_cases hA : HasStrictBalance A
  · exact hA.mono Finset.subset_union_left
  · by_cases hB : HasStrictBalance B
    · exact hB.mono Finset.subset_union_right
    · have hUA := hS.isUnilateralTriple_left
      have hUB := hS.isUnilateralTriple_right_dual
      obtain ⟨σA, hmajA⟩ := exists_unilateral_canonical_order hUA hA
      have hnbB' : ¬ HasStrictBalance (B.map OrderDual.toDual.toEmbedding) :=
        fun h => hB (hasStrictBalance_of_dual h)
      obtain ⟨σB, hmajB⟩ := exists_unilateral_canonical_order hUB hnbB'
      have hpinA := private_cohort_common_gate_pin_le hprivA σA hmajA
      have hsoleB' : ∀ d₁ ∈ lowerDist (B.map OrderDual.toDual.toEmbedding),
          ∀ d₂ ∈ lowerDist (B.map OrderDual.toDual.toEmbedding),
          (omissionSet (B.map OrderDual.toDual.toEmbedding) d₁).card = 2 →
          (omissionSet (B.map OrderDual.toDual.toEmbedding) d₂).card = 2 →
          omissionSet (B.map OrderDual.toDual.toEmbedding) d₁ =
            omissionSet (B.map OrderDual.toDual.toEmbedding) d₂ := by
        intro d₁ hd₁ d₂ hd₂ hc₁ hc₂
        have hu₁ : OrderDual.ofDual d₁ ∈ upperDist B := mem_lowerDist_dual.1 (by simpa using hd₁)
        have hu₂ : OrderDual.ofDual d₂ ∈ upperDist B := mem_lowerDist_dual.1 (by simpa using hd₂)
        have hom₁ : omissionSet (B.map OrderDual.toDual.toEmbedding) d₁ =
            (omissionSet B (OrderDual.ofDual d₁)).map OrderDual.toDual.toEmbedding := by
          simpa using omissionSet_dual (T := B) (OrderDual.ofDual d₁)
        have hom₂ : omissionSet (B.map OrderDual.toDual.toEmbedding) d₂ =
            (omissionSet B (OrderDual.ofDual d₂)).map OrderDual.toDual.toEmbedding := by
          simpa using omissionSet_dual (T := B) (OrderDual.ofDual d₂)
        rw [hom₁, Finset.card_map] at hc₁
        rw [hom₂, Finset.card_map] at hc₂
        rw [hom₁, hom₂, hsoleB _ hu₁ _ hu₂ hc₁ hc₂]
      have hpfB := sole_pair_is_01 hUB σB hmajB hsoleB'
      have hpinB' : pinProb (B.map OrderDual.toDual.toEmbedding) (σB 2).1 < 1 / 8 :=
        unilateral_pair_free_pin_lt_eighth hUB σB hmajB
          (fun d hd => (hpfB d hd).1) (fun d hd => (hpfB d hd).2)
      obtain ⟨b, hbB, hb_eq⟩ := Finset.mem_map.1 (σB 2).2
      have hpinB : upperPinProb B b < 1 / 8 := by
        rw [← pinProb_dual_eq_upperPinProb B b]
        have heq : OrderDual.toDual b = (σB 2).1 := hb_eq
        rwa [heq]
      exact split_six_strictBalance_of_pin_sum_lt_third hS (σA 2).2 hbB (by linarith)

end SplitSixBalance

end DesignatedAntichainBalance
