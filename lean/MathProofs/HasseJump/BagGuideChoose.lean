import MathProofs.HasseJump.BagGuideOrder
import MathProofs.HasseJump.BagGuideQuery

/-! # Choosing the actual split for a recursive call

Use flow first. Only when it fails, keep the protected guess paired with
each solution from its deletion tree. This ties the component and private
leaf bounds to the deletion set actually returned.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour Select

variable {n t p : ℕ} {G : Fin n → Fin n → Bool} {U W S Y D : Area n}

def backups (G : Fin n → Fin n → Bool) (U W : Area n) (t p : ℕ) :=
  (guesses W t).biUnion fun Y =>
    (search (growFind (induced G U) Y p) t ∅).image fun X => (X ∩ U, Y)

theorem backups_iff :
    (backups G U W t p).Nonempty ↔ (growSets (induced G U) W t p).Nonempty := by
  simp only [backups, growSets, secondSets, biUnion_nonempty, image_nonempty]

def chooseSplit (G : Fin n → Fin n → Bool) (U W : Area n) (t p : ℕ) :=
  let F := flowSets G U W t
  if F.Nonempty then pickPair (F.image fun S => (S, ∅))
  else pickPair (backups G U W t p)

theorem chooseSplit_none (sym : ∀ u v, G u v = G v u) (pos : 0 < p) (inside : W ⊆ U) :
    chooseSplit G U W t p = none ↔ ¬ (First (induced G U) W t ∨ Second (induced G U) W t p) := by
  rw [← flowSets_iff inside, ← growSets_iff (induced_sym sym) pos, ← backups_iff]
  simp only [chooseSplit]
  split <;> simp_all only [pickPair_none, image_nonempty, true_or, not_true_eq_false,
    false_or]

def SplitOK (G : Fin n → Fin n → Bool) (U W : Area n) (t p : ℕ) (S Y : Area n) : Prop :=
  S ⊆ U ∧ S.card ≤ t ∧ ∀ D ∈ residual G U S,
    (D ∩ Y = ∅ → (D ∩ W).card ≤ 3*t) ∧ (D ∩ Y ≠ ∅ → D.card ≤ p)

theorem chooseSplit_ok (sym : ∀ u v, G u v = G v u) (pos : 0 < p) (inside : W ⊆ U)
    (marks : W.card = 4*t+1) (e : chooseSplit G U W t p = some (S,Y)) :
    SplitOK (induced G U) U W t p S Y := by
  simp only [chooseSplit] at e
  split at e
  · obtain ⟨X, hx, eq⟩ := mem_image.mp (pickPair_some e)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨sub,size,low⟩ := firstSets_budget sym inside (flowSets_subset inside hx)
    refine ⟨sub,size,fun D hD => ?_⟩
    obtain ⟨v,hv,rfl⟩ := residual_mem hD
    exact ⟨fun _ => low v hv, fun h => (h (inter_empty _)).elim⟩
  · obtain ⟨A, ha, mem⟩ := mem_biUnion.mp (pickPair_some e)
    obtain ⟨X, hx, eq⟩ := mem_image.mp mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ha
    obtain ⟨sol,low⟩ := (growFind_grows (induced_sym sym) pos).sound hx (by simp)
    have size : X.card ≤ t := by simpa using low
    have sol' := Solution.interior (sub.trans inside) sol
    refine ⟨inter_subset_right, (card_le_card inter_subset_left).trans size, fun D hD => ?_⟩
    obtain ⟨v,hv,rfl⟩ := residual_comp hD
    rcases Solution.set_budget (induced_sym sym) sub card marks sol' v hv with hit | miss
    · exact ⟨fun h => (hit.1 (disjoint_iff_inter_eq_empty.mpr h)).elim, fun _ => hit.2⟩
    exact ⟨fun _ => miss.2.trans (by omega),
      fun h => (h (disjoint_iff_inter_eq_empty.mp miss.1)).elim⟩

/-- A nonprivate child fits and is strictly smaller. -/
theorem SplitOK.child (ok : SplitOK G U W t p S Y) (inside : W ⊆ U)
    (marks : W.card = 4*t+1) (sub : D ⊆ U) (hD : D ∈ residual G U S) (miss : D ∩ Y = ∅) :
    D ∪ S ⊆ U ∧ (D ∪ S).card < U.card ∧
    (D ∩ W) ∪ S ⊆ D ∪ S ∧ ((D ∩ W) ∪ S).card ≤ 4*t := by
  have sub' := union_subset sub ok.1
  have size := ok.2.1
  have bound := (ok.2.2 D hD).1 miss
  have fits : ((D ∩ W) ∪ S).card ≤ 4*t := (card_union_le _ _).trans (by omega)
  refine ⟨sub', card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub', ?_⟩),
    union_subset_union inter_subset_left (subset_refl _), fits⟩
  intro eq
  have all : W ⊆ (D ∩ W) ∪ S := by
    intro x hx
    rcases mem_union.mp (inside.trans_eq eq.symm hx) with m | m
    · exact mem_union_left _ (mem_inter.mpr ⟨m,hx⟩)
    exact mem_union_right _ m
  have le := card_le_card all
  omega

end HasseJump.Frontier.Detour.Guide
