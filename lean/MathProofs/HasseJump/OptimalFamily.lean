import MathProofs.HasseJump.Recovery
import MathProofs.HasseJump.Cancellation
import MathProofs.HasseJump.Ranking

/-! # Testing optimal required sets and counting a conditioned family -/
namespace HasseJump
open Finset HasseTreedepth

variable {X : Type*} [DecidableEq X] [Fintype X]

def indicatorWeight (T : X → X → Bool) (e : X × X) := if T e.1 e.2 then 1 else 0

theorem indicatorWeight_eq (T R : X → X → Bool) :
    selectionWeight (indicatorWeight T) R = (arcsOf R ∩ arcsOf T).card := by
  unfold selectionWeight indicatorWeight
  rw [sum_boole]
  simp only [Nat.cast_id]
  apply congrArg Finset.card
  ext ⟨x,y⟩
  simp only [mem_filter, mem_inter, mem_arcsOf]

variable (lt : X → X → Prop) [DecidableRel lt] (w : X × X → ℕ)
  (v0 : X) (S : Schedule X)

def meetsAll (T : X → X → Bool) : Bool :=
  weightedRun (indicatorWeight T) allStates (coversB lt) v0 S == cardRel T

def optimalTest (T : X → X → Bool) : Bool :=
  meetsAll lt v0 S T && (selectionWeight w T == weightedRun w allStates (coversB lt) v0 S)

variable [IsStrictOrder X lt] {parent : X → Option X}
  (hc : ∀ x y, coversB lt x y = true → Anc parent x y ∨ Anc parent y x)
  (hs : IsSched parent S)
include hc hs

/-- This test works for arbitrary requests, including noncovers and cycles. -/
theorem meetsAll_iff (T : X → X → Bool) :
    meetsAll lt v0 S T = true ↔ Feasible (coversB lt) T := by
  obtain ⟨u, hu, eq, best⟩ := weightedRun_optimal (indicatorWeight T) hc hs v0
  rw [meetsAll, beq_iff_eq, eq, indicatorWeight_eq, cardRel]
  constructor
  · intro h
    have e := eq_of_subset_of_card_le inter_subset_right h.ge
    refine feasible_iff_realized.mpr ⟨u, hu, fun x y hxy => ?_⟩
    have a : (x,y) ∈ arcsOf T := mem_arcsOf.mpr hxy
    rw [← e] at a
    exact mem_arcsOf.mp (mem_inter.mp a).1
  · intro h
    obtain ⟨v, hv, adj⟩ := feasible_iff_realized.mp h
    have b := (best v hv).trans_eq eq
    rw [indicatorWeight_eq, indicatorWeight_eq] at b
    refine le_antisymm (card_le_card inter_subset_right) (le_trans (card_le_card ?_) b)
    exact fun e he => mem_inter.mpr ⟨mem_arcsOf.mpr (adj _ _ (mem_arcsOf.mp he)), he⟩

theorem optimalTest_iff (T : X → X → Bool) :
    optimalTest lt w v0 S T = true ↔ Feasible (coversB lt) T ∧
      ∀ R, Feasible (coversB lt) R → selectionWeight w R ≤ selectionWeight w T := by
  obtain ⟨f, hf⟩ := coversB_labelable (lt := lt)
  rw [optimalTest, Bool.and_eq_true, meetsAll_iff lt v0 S hc hs, beq_iff_eq,
    run_eq_maxSel w hs _ coversB_asym hc f hf allStates (fun _ _ => Iff.rfl) v0]
  refine and_congr_right fun ht => ⟨?_, ?_⟩
  · intro eq R h
    obtain ⟨a, ha⟩ := h.2.2.2
    rw [eq]
    exact le_maxSel w (lam := a) ⟨h.1, h.2.1, h.2.2.1, ha⟩
  · intro best
    obtain ⟨a, ha⟩ := ht.2.2.2
    exact le_antisymm (le_maxSel w (lam := a) ⟨ht.1, ht.2.1, ht.2.2.1, ha⟩)
      (maxSel_le w fun R b h => best R ⟨h.1,h.2.1,h.2.2.1,b,h.2.2.2⟩)

theorem signed_optimal (family : Finset (X → X → Bool)) :
    ∑ T ∈ family.filter (fun T => selectionWeight w T = weightedRun w allStates (coversB lt) v0 S),
        contribution (coversB lt) T = ((family.filter (fun T => optimalTest lt w v0 S T = true)).card : ℤ) := by
  rw [signed_count]
  congr 2
  ext T
  classical
  rw [mem_filter, mem_filter, mem_filter]
  simp only [optimalTest, Bool.and_eq_true, meetsAll_iff lt v0 S hc hs, beq_iff_eq]
  tauto

theorem rank_optimal (family : Finset (X → X → Bool)) (es : List (X × X))
    (all : ∀ x y, coversB lt x y = true → (x,y) ∈ es) :
    let s := family.filter fun T => optimalTest lt w v0 S T = true
    let ts := es.map fun e (T : X → X → Bool) => T e.1 e.2
    (∀ T ∈ s, decisionRank ts s T < s.card ∧
      decisionUnrank ts s (decisionRank ts s T) = {T}) ∧
    ∀ i, i < s.card → ∃ T ∈ s, decisionRank ts s T = i := by
  intro s ts
  exact decision_inverse ts s (cover_separates _ es all s fun T h =>
    ((optimalTest_iff lt w v0 S hc hs T).mp (mem_filter.mp h).2).1)

end HasseJump
