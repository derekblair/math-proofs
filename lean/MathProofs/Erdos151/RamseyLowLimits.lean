import MathProofs.Erdos151.RamseyReachEndpoint
import MathProofs.Erdos151.RamseyLowGain
import MathProofs.Erdos151.RamseyFullBlankDeficit

/-! At 127 edges four blanks and 39 incidences leave at most
22 private vertices. Combine the new sparse restriction with
the shorter endpoint list. -/
open Finset
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

set_option synthInstance.maxSize 2048 in
theorem four127_private {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 254) (t : (blank L).card = 4)
    (s : (∑ x, (L x).card) = 39) : (once L).card ≤ 22 := by
  have := four_full39 long ok (by omega) s t
  have := Low127.exclude long ok m t s
  omega

set_option synthInstance.maxSize 2048 in
/-- In the first possible edge count at 39 incidences only four
inventories remain. All have at most one triple and no quad. -/
theorem shapes127 {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 254) (s : (∑ x, (L x).card) = 39) :
    (quads L).card = 0 ∧
    (((blank L).card = 3 ∧
      (((once L).card = 23 ∧ (twice L).card = 8 ∧ (triples L).card = 0) ∨
       ((once L).card = 24 ∧ (twice L).card = 6 ∧ (triples L).card = 1))) ∨
     ((blank L).card = 4 ∧
      (((once L).card = 21 ∧ (twice L).card = 9 ∧ (triples L).card = 0) ∨
       ((once L).card = 22 ∧ (twice L).card = 7 ∧ (triples L).card = 1)))) := by
  have h := of_layer (residual_of_layer ok) ok
  obtain ⟨lo,hi⟩ := h.singleton_count
  have few : (blank L).card ≤ 4 := by
    by_contra! many
    have := five127_floor long ok m many
    omega
  have cap (t : (blank L).card = 4) := four127_private long ok m t s
  have total : 2*(blank L).card + (once L).card ≤ 30 := by
    by_cases t : (blank L).card = 4
    · have := cap t
      omega
    omega
  have small (v) : (L v).card ≤ 3 := by have := label_limit L v; omega
  have zero : (quads L).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v i
    have eq : (L v).card = 4 := (mem_filter.mp i).2
    have := small v
    omega
  have := count_triples small
  have := exact_doubles h
  refine ⟨zero,?_⟩
  by_cases t : (blank L).card = 4
  · exact .inr ⟨t,by omega⟩
  exact .inl ⟨by omega,by omega⟩

def lowLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  reachLimits A L m t p s ∧ (m = 254 → t = 4 → s = 39 → p ≤ 22)

def SparseAfterLowLimits : Prop := SparseWithLayer lowLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterLowLimits.reduce (test : SparseAfterLowLimits) :
    SparseAfterReachLimits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,four127_private long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_low_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterLowLimits)
    (first : EndpointTest 131 reach131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_reach_endpoint G hk n h short (SparseAfterLowLimits.reduce sparse) first second

end Erdos151
