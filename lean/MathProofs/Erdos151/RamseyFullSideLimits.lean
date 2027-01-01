import MathProofs.Erdos151.RamseyFullSideObstruction
import MathProofs.Erdos151.RamseyFullSide40

/-! Throughout the sparse long-row range, five blanks leave at most
twenty-two private vertices. The three remaining cases all force the
positive labels to concentrate on the same row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
private theorem five_ceiling (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 260) (t : (blank L).card = 5)
    (p : (once L).card = 23) : (∑ x, (L x).card) ≤ 41 := by
  let g := residual_of_layer ok
  have := g.at126.lower
  have packed := quad_pass (of_layer g ok) (by rw [g.mass_eq]; omega)
  unfold QuadPass at packed
  rw [g.mass_eq] at packed
  by_contra! high
  have charge := Nat.mul_le_mul_right (264 - ∑ x, (X x).card)
    (show 1 ≤ (∑ x, (L x).card) + 3*(blank L).card + 2*(once L).card - 102 by omega)
  rw [one_mul] at charge
  exact no_seven126 ok (by omega) (by omega)

set_option synthInstance.maxSize 2048 in
theorem five_full_side (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 260) (t : (blank L).card = 5) : (once L).card ≤ 22 := by
  by_contra! large
  have p : (once L).card = 23 := by have := five_private long ok t; omega
  have ceiling := five_ceiling ok upper t p
  by_cases low : (∑ x, (X x).card) ≤ 256
  · have := five_through41 long ok low t ceiling
    omega
  have floor := long39 long ok
  by_cases first : (∑ x, (L x).card) = 39
  · have := (private39 long ok first).1 t
    omega
  let g := residual_of_layer ok
  have h := of_layer g ok
  obtain ⟨_,even⟩ := mass_even g.graph univ
  have mass_eq := g.mass_eq
  have cases : (mass g.graph univ = 260 ∧ (∑ z, (L z).card) = 40) ∨
      (258 ≤ mass g.graph univ ∧ (∑ z, (L z).card) = 41) := by
    by_cases mid : (∑ x, (X x).card) ≤ 258 ∧ (∑ z, (L z).card) ≤ 40
    · have := five_through40 long ok mid.1 t mid.2
      omega
    omega
  have small := Five129.high_small h p.ge (by omega)
  obtain ⟨w,few,hit⟩ := FullSide.concentration h (covers_blanks ok) t p small FullSide.obstruction
  have blanks := Five128.blank_four h (covers_blanks ok) t p
  have ledger := exact_ledger h
  have balance := blank_load_sum g.graph L
  have fee := gain_fee h
  have bound := sum_nine_through41 ok g long ceiling
  rcases cases with ⟨m,s⟩|⟨m,s⟩
  · exact FullSide.exclude40 h m t p s w few hit (by omega)
  exact FullSide.exclude41 h m t p s w few (by omega)

def fullSideLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  five129Limits A L m t p s ∧ (t = 5 → p ≤ 22)

def SparseAfterFullSide : Prop := SparseWithLayer fullSideLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFullSide.reduce (test : SparseAfterFullSide) :
    SparseAfterFive129Limits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,five_full_side long ok r.upper⟩)

end MarkSums
open MarkSums

theorem bound_from_full_side_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFullSide)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_five129_limits G hk n h short (SparseAfterFullSide.reduce sparse) first second

end Erdos151
