import MathProofs.ErdosGyarfas.DiameterFour.L2Chart
import MathProofs.ErdosGyarfas.DiameterFour.MergedChart
import MathProofs.ErdosGyarfas.DiameterFour.TreeChart
import MathProofs.ErdosGyarfas.DiameterFour.MixedHub43.Defs
import MathProofs.ErdosGyarfas.DiameterFour.Completion

/-!
# Shared definitions for `SingleHub40` (and `SingleHub39`)

Common rim-label lists, eligible layer-three horizontal edge lists, and decidable membership
lemmas shared by the generated certificate/normalization modules and case-analysis proofs of
`SingleHub40` (order `40`) and `SingleHub39` (order `39`).
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.Defs

open RootedTree TreeChart MergedChart L2Chart MixedHub43.Defs

/-- All `20` rim labels `20..39` of an order-`40` L2-horizontal chart. -/
def s40RimL2 : List ℕ := (List.range 20).map (· + 20)

/-- All `19` rim labels `21..39` of an order-`40` merged-tree chart. -/
def s40RimM : List ℕ := (List.range 19).map (· + 21)

/-- All `54` eligible layer-three horizontal edges in a tight far-root tree:
`10 ≤ a < b < 22` and not both endpoints in the same far branch (`1` or `2`). -/
def eligHorTree : List (ℕ × ℕ) :=
  (TreeChart.parents.flatMap fun a =>
    (TreeChart.parents.filter fun b => a < b).map (a, ·)).filter fun e =>
      anc e.1 != anc e.2 || anc e.1 == 3

/-- The `43` eligible horizontal edges avoiding label `18` (used in `n = 40`, `2h2f`). -/
def eligHorNo18 : List (ℕ × ℕ) :=
  eligHorTree.filter fun e => e.1 != 18 && e.2 != 18

/-- The `38` eligible horizontal edges having at least one endpoint in branch `3`
(non-AB edges, used after anchoring `(10, 18)`). -/
def eligHorNoAB : List (ℕ × ℕ) :=
  eligHorTree.filter fun e => anc e.1 == 3 || anc e.2 == 3

/-- The `22` eligible non-AB horizontal edges not joining a far branch to `18` or `20`
(used after anchoring `(10, 19)` in `SingleHub39`). -/
def eligHorNo18_20 : List (ℕ × ℕ) :=
  eligHorNoAB.filter fun e => !(anc e.1 != 3 && (e.2 == 18 || e.2 == 20))

/-- The `6` horizontal edges with both endpoints in branch `3` (`18..21`). -/
def eligHorC : List (ℕ × ℕ) :=
  eligHorTree.filter fun e => anc e.1 == 3 && anc e.2 == 3

theorem mem_s40RimL2_iff {p : ℕ} : p ∈ s40RimL2 ↔ 20 ≤ p ∧ p < 40 := by
  simp only [s40RimL2, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨p - 20, by omega, by omega⟩

theorem mem_s40RimM_iff {p : ℕ} : p ∈ s40RimM ↔ 21 ≤ p ∧ p < 40 := by
  simp only [s40RimM, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨p - 21, by omega, by omega⟩

theorem eligHorTree_nodup : eligHorTree.Nodup := by decide +kernel
theorem eligHorNo18_nodup : eligHorNo18.Nodup := by decide +kernel
theorem eligHorNoAB_nodup : eligHorNoAB.Nodup := by decide +kernel
theorem eligHorNo18_20_nodup : eligHorNo18_20.Nodup := by decide +kernel
theorem eligHorC_nodup : eligHorC.Nodup := by decide +kernel

theorem mem_eligHorTree_iff {a b : ℕ} :
    (a, b) ∈ eligHorTree ↔ 10 ≤ a ∧ a < b ∧ b < 22 ∧ (anc a ≠ anc b ∨ anc a = 3) := by
  simp only [eligHorTree, List.mem_filter, List.mem_flatMap, List.mem_map,
    TreeChart.mem_parents_iff, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a', ⟨ha1, ha2⟩, b', ⟨⟨hb1, hb2⟩, hab⟩, h⟩, hanc⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨ha1, hab, hb2, hanc⟩
  · rintro ⟨ha, hab, hb, hanc⟩
    exact ⟨⟨a, ⟨ha, by omega⟩, b, ⟨⟨by omega, hb⟩, hab⟩, rfl⟩, hanc⟩

theorem mem_eligHorNo18_iff {a b : ℕ} :
    (a, b) ∈ eligHorNo18 ↔ (a, b) ∈ eligHorTree ∧ a ≠ 18 ∧ b ≠ 18 := by
  simp [eligHorNo18]

theorem mem_eligHorNoAB_iff {a b : ℕ} :
    (a, b) ∈ eligHorNoAB ↔ (a, b) ∈ eligHorTree ∧ (anc a = 3 ∨ anc b = 3) := by
  simp [eligHorNoAB]

theorem mem_eligHorNo18_20_iff {a b : ℕ} :
    (a, b) ∈ eligHorNo18_20 ↔
      (a, b) ∈ eligHorNoAB ∧ ¬(anc a ≠ 3 ∧ (b = 18 ∨ b = 20)) := by
  simp only [eligHorNo18_20, List.mem_filter, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne]
  tauto

theorem mem_eligHorC_iff {a b : ℕ} :
    (a, b) ∈ eligHorC ↔ (a, b) ∈ eligHorTree ∧ anc a = 3 ∧ anc b = 3 := by
  simp [eligHorC]

end MathProofs.ErdosGyarfas.DiameterFour.SingleHub40.Defs
