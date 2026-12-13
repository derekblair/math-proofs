import MathProofs.DesignatedAntichainBalance.FourDisjoint
import MathProofs.DesignatedAntichainBalance.Witnesses

/-!
# Counting conflicts between omission types

The two-element sets counted here are pairs of *types*, separately on each side.
A single such pair can produce two flagged edges. Choosing one common label for
each conflict still covers all flags, so the four-disjoint theorem applies.
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle

section ConflictBudget

variable {α : Type*} [DecidableEq α]

/-- Unordered pairs of distinct intersecting members of a family. -/
def typeConflicts (F : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  ((F ×ˢ F).filter fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).Nonempty).image
    fun p => {p.1, p.2}

private theorem common_member {F : Finset (Finset α)} {e : Finset (Finset α)}
    (he : e ∈ typeConflicts F) : ∃ x, ∀ A ∈ e, x ∈ A := by
  obtain ⟨⟨A,B⟩, hp, rfl⟩ := mem_image.1 he
  obtain ⟨x, hx⟩ := (mem_filter.1 hp).2.2
  obtain ⟨ha, hb⟩ := mem_inter.1 hx
  refine ⟨x, ?_⟩
  intro E hE
  simp only [mem_insert, mem_singleton] at hE
  rcases hE with rfl | rfl
  · exact ha
  · exact hb

variable [PartialOrder α] [Fintype α]

/-- Total conflicts, counting the lower and upper families separately. -/
noncomputable def typeConflictCount (T : Finset α) : ℕ :=
  (typeConflicts ((lowerDist T).image (omissionSet T))).card +
  (typeConflicts ((upperDist T).image (omissionSet T))).card

/-- The type-pair budget of `balance-overlap-thresholds.md` at every ambient size. -/
theorem type_conflict_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hsize : typeConflictCount T + 4 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (18 *
      ((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) := by
  let L := typeConflicts ((lowerDist T).image (omissionSet T))
  let R := typeConflicts ((upperDist T).image (omissionSet T))
  have hpick : ∀ e : ↥(L ∪ R), ∃ x, ∀ A ∈ e.val, x ∈ A := fun e =>
    (mem_union.1 e.property).elim common_member common_member
  choose pick hhit using hpick
  let K := univ.image pick
  have hK : (K ∩ T).card ≤ typeConflictCount T := by
    calc (K ∩ T).card ≤ K.card := card_le_card inter_subset_left
      _ ≤ (univ : Finset ↥(L ∪ R)).card := card_image_le
      _ = (L ∪ R).card := by simp
      _ ≤ L.card + R.card := card_union_le _ _
  refine overlap_budget_balance hT hcaps (K := K ∩ T) inter_subset_right (by omega) ?_
  intro x y hxy
  have side : ∀ D : Finset α, typeConflicts (D.image (omissionSet T)) ⊆ L ∪ R →
      ∀ a ∈ D, ∀ b ∈ D, omissionSet T a = {x.val, y.val} →
      omissionSet T a ≠ omissionSet T b → (omissionSet T a ∩ omissionSet T b).Nonempty →
      x.val ∈ K ∩ T ∨ y.val ∈ K ∩ T := by
    intro D hD a ha b hb heq hne hi
    have he : {omissionSet T a, omissionSet T b} ∈ L ∪ R := by
      apply hD
      refine mem_image.2 ⟨(omissionSet T a, omissionSet T b), mem_filter.2 ⟨?_, hne, hi⟩, rfl⟩
      exact mem_product.2 ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩
    let e : ↥(L ∪ R) := ⟨_, he⟩
    have hx := hhit e (omissionSet T a) (mem_insert_self _ _)
    have hm : pick e ∈ K := mem_image_of_mem _ (mem_univ e)
    rw [heq, mem_insert, mem_singleton] at hx
    exact hx.elim (fun h => Or.inl (mem_inter.2 ⟨h ▸ hm, x.property⟩))
      (fun h => Or.inr (mem_inter.2 ⟨h ▸ hm, y.property⟩))
  rcases hxy.2 with ⟨a, ha, b, hb, heq, hne, hi⟩ | ⟨a, ha, b, hb, heq, hne, hi⟩
  · exact side (lowerDist T) subset_union_left a ha b hb heq hne hi
  · exact side (upperDist T) subset_union_right a ha b hb heq hne hi

end ConflictBudget

section WitnessCounts

/-- A computable presentation of the same two families on an explicit finite order. -/
private def dagConflictCount {n : ℕ} (P : FinDAG n) (T : Finset (FinPoset P)) : ℕ :=
  let lo := univ.filter fun x : FinPoset P => x ∉ T ∧ ∃ t ∈ T, P.rel x.val t.val = true
  let hi := univ.filter fun x : FinPoset P => x ∉ T ∧ ∃ t ∈ T, P.rel t.val x.val = true
  let om := fun x : FinPoset P => T.filter fun t =>
    ¬ (x = t ∨ P.rel x.val t.val = true) ∧ ¬ (t = x ∨ P.rel t.val x.val = true)
  (typeConflicts (lo.image om)).card + (typeConflicts (hi.image om)).card

private theorem dagConflictCount_eq {n : ℕ} (P : FinDAG n) (T : Finset (FinPoset P)) :
    typeConflictCount T = dagConflictCount P T := by
  have hlo : lowerDist T =
      univ.filter fun x : FinPoset P => x ∉ T ∧ ∃ t ∈ T, P.rel x.val t.val = true := by
    ext x
    rw [mem_lowerDist, mem_filter, and_iff_right (mem_univ _)]
    rfl
  have hhi : upperDist T =
      univ.filter fun x : FinPoset P => x ∉ T ∧ ∃ t ∈ T, P.rel t.val x.val = true := by
    ext x
    rw [mem_upperDist, mem_filter, and_iff_right (mem_univ _)]
    rfl
  have hom : omissionSet T = fun x : FinPoset P => T.filter fun t =>
      ¬ (x = t ∨ P.rel x.val t.val = true) ∧ ¬ (t = x ∨ P.rel t.val x.val = true) := by
    funext x
    ext t
    rw [mem_omissionSet, mem_filter]
    rfl
  rw [typeConflictCount, hlo, hhi, hom]
  rfl

/-- Sharpness at budgets zero, one and two. Each witness has three more labels than
its conflict count and no strictly balanced pair inside the designated antichain. -/
theorem type_conflict_sharp {k : ℕ} (hk : k ≤ 2) :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Fintype α) (_ : DecidableEq α) (T : Finset α),
      IsDesignatedAntichain T ∧ HasSideCaps T 2 2 ∧ T.card = k + 3 ∧
      typeConflictCount T = k ∧ ¬ HasStrictBalance T := by
  interval_cases k
  · let P := mkFinDAG relN7 (by decide)
    let T := univ.filter fun x : FinPoset P => x.val.val < 3
    obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 3 2 2 (by
      change checkAntiAndCaps relN7 3 2 2 = true
      decide)
    have hno := (checkAllPairsImbalanced_sound P 3 18 (by
      change checkAllPairsImbalanced relN7 3 18 = true
      decide)).2
    refine ⟨FinPoset P, inferInstance, inferInstance, inferInstance, T, hanti, hcaps, ?_, ?_, hno⟩
    · unfold T P
      decide
    · rw [dagConflictCount_eq]
      unfold T P
      decide
  · let P := mkFinDAG relN11 (by decide)
    let T := univ.filter fun x : FinPoset P => x.val.val < 4
    obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 4 2 2 (by
      change checkAntiAndCaps relN11 4 2 2 = true
      decide)
    have hno := (checkAllPairsImbalanced_sound P 4 154 (by
      change checkAllPairsImbalanced relN11 4 154 = true
      decide)).2
    refine ⟨FinPoset P, inferInstance, inferInstance, inferInstance, T, hanti, hcaps, ?_, ?_, hno⟩
    · unfold T P
      decide
    · rw [dagConflictCount_eq]
      unfold T P
      decide
  · let P := mkFinDAG relN15 (by decide)
    let T := univ.filter fun x : FinPoset P => x.val.val < 5
    obtain ⟨hanti, hcaps⟩ := checkAntiAndCaps_sound P 5 2 2 (by
      change checkAntiAndCaps relN15 5 2 2 = true
      decide)
    have hno := (checkAllPairsImbalanced_sound P 5 1374 (by
      change checkAllPairsImbalanced relN15 5 1374 = true
      decide)).2
    refine ⟨FinPoset P, inferInstance, inferInstance, inferInstance, T, hanti, hcaps, ?_, ?_, hno⟩
    · unfold T P
      decide
    · rw [dagConflictCount_eq]
      unfold T P
      decide

end WitnessCounts

end DesignatedAntichainBalance
