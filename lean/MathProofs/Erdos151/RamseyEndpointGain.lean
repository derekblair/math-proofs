import MathProofs.Erdos151.RamseyFloor127Limits

/-! A row of six leaves 33 vertices after deleting its mark and
neighbors. A second deletion leaving 26 must therefore have degree
six. Keep the gain at this order and at every other restored order. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label} {K : Label}

def hasSixRow (L : Point → Label) (K : Label) : Prop :=
  ∃ a b : Fin 6, a ≠ b ∧ K = {a,b} ∧ (row L b).card = 6

def pairBonus (L : Point → Label) (K : Label) :=
  let n := restoredOrder L K
  if n = 26 then (if hasSixRow L K then 1 else 0)
  else DeepFloors.base n + 160 - 9*n

def pairLoss (L : Point → Label) (K : Label) :=
  if restoredOrder L K = 26 then (if K ⊆ tall L then 1 else 0) else 0

local notation "mark" => (fun a : Fin 6 => @Sum.inr Point (Option (Fin 6)) (some a))

set_option synthInstance.maxSize 2048 in
theorem six_row_floor (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (six : hasSixRow L K)
    (size : (lifted L (univ \ K)).card = 26) :
    150 ≤ mass (rebuild r L) (lifted L (univ \ K)) := by
  obtain ⟨a,b,ne,rfl,small⟩ := six
  have m : mark a ∈ dual (rebuild r L) univ (mark b) :=
    mem_dual.mpr ⟨mem_univ _,fun e => ne (mark_injective e),fun e => e⟩
  have first := dual_size (G := rebuild r L) (mem_univ (mark b))
  rw [show (univ : Finset World).card = 41 by simp,mark_degree r L b,small] at first
  rw [← two_deletions r L a b] at size ⊢
  have second := dual_size (G := rebuild r L) m
  exact ((rebuild_thin ok r).away (mem_univ (mark b))).cut26_at_six m size (by omega)

def PairFloors (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  ∀ K ∈ pairs, restoredOrder L K < 29 ∧
    18 * restoredOrder L K + 2 * pairBonus L K ≤
      mass A (Frozen.inside L (univ \ K)) +
        2 * (∑ x ∈ Frozen.inside L (univ \ K), (L x).card) + 320 + 2 * pairLoss L K

set_option synthInstance.maxSize 2048 in
theorem pair_floors (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) : PairFloors r.graph L := by
  intro K i
  have four : (univ \ K).card = 4 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp i).2]
  have eq : (lifted L (univ \ K)).card = restoredOrder L K := by
    rw [card_lifted,four,restoredOrder]
  have cut := rebuild_thin_inside ok r (univ \ K)
  rw [four] at cut
  have high := cut.excludes ((active_inputs (V := World)).eight29 _)
  rw [eq] at high
  refine ⟨high,?_⟩
  rw [← rebuild_mass_inside r L (univ \ K)]
  unfold pairBonus pairLoss
  by_cases size : restoredOrder L K = 26
  · simp only [size,if_true]
    by_cases six : hasSixRow L K
    · rw [if_pos six]
      have := six_row_floor ok r six (eq.trans size)
      omega
    rw [if_neg six]
    have bound := pair_floor_with_loss ok r K i
    rw [eq,size] at bound
    by_cases both : K ⊆ tall L
    · rw [if_pos both] at bound ⊢
      omega
    rw [if_neg both] at bound ⊢
    omega
  simp only [size,if_false]
  have low := DeepFloors.base_floor cut
  rw [eq] at low
  have line := raised_line _ high
  rw [DeepFloors.raised,if_neg size] at line
  omega

end Erdos151.MarkSums
