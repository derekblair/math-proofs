import MathProofs.Erdos151.RamseyQuadReachLimits
import MathProofs.Erdos151.RamseyFiveRows41

/-! Through 128 edges and 41 incidences the long layer with five
blanks has at most 22 private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

set_option synthInstance.maxSize 2048 in
theorem five_through41 {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 256) (t : (blank L).card = 5)
    (s : (∑ x, (L x).card) ≤ 41) : (once L).card ≤ 22 := by
  let g := residual_of_layer ok
  obtain ⟨_,even⟩ := mass_even g.graph univ
  rw [g.mass_eq] at even
  have := g.at126.lower
  have cap := five_private long ok t
  by_cases first : (∑ x, (X x).card) = 252
  · have := long40_at126 long ok first
    by_cases low : (∑ x, (L x).card) = 40
    · have := forty_private long ok first low
      omega
    by_contra! many
    exact forty_one long ok first (by omega) (.inl ⟨t,by omega⟩)
  by_cases second : (∑ x, (X x).card) = 254
  · have := five127_floor long ok second t.ge
    by_cases high : (∑ x, (L x).card) = 41
    · exact five127_private long ok second t high
    by_contra! many
    exact forty127 long ok second (by omega) (.inl ⟨t,by omega⟩)
  have last : (∑ x, (X x).card) = 256 := by omega
  have := five128_floor long ok last t.ge
  by_cases low : (∑ x, (L x).card) = 40
  · exact limits128 long ok last low t
  exact Five128.exclude41 long ok last t (by omega)

def five41Limits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  quadReachLimits A L m t p s ∧ (m ≤ 256 → t = 5 → s ≤ 41 → p ≤ 22)

def SparseAfterFive41Limits : Prop := SparseWithLayer five41Limits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFive41Limits.reduce (test : SparseAfterFive41Limits) :
    SparseAfterQuadReach := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,five_through41 long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_five41_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFive41Limits)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_quad_reach G hk n h short (SparseAfterFive41Limits.reduce sparse) first second

end Erdos151
