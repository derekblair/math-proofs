import MathProofs.Erdos151.RamseyFortyLimits
import MathProofs.Erdos151.RamseySixDoubles
import MathProofs.Erdos151.RamseyOneTriple127
import MathProofs.Erdos151.RamseySixSpare

/-! At 127 edges, five or more blanks require forty incidences,
and six blanks allow at most twenty private vertices at any
incidence count. At 128 edges, five blanks at 39 incidences
require exactly twenty private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem five39_limit (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 256) (s : (∑ x, (L x).card) = 39)
    (t : (blank L).card = 5) : (once L).card = 20 := by
  obtain ⟨lo,hi⟩ := (deficient39 long ok upper s).2 t
  by_contra ne
  let g := residual_of_layer ok
  exact SixDoubles.exclude39 long ok g (g.mass_eq.le.trans upper) t (by omega) s

set_option synthInstance.maxSize 2048 in
theorem five127_floor (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 254) (many : 5 ≤ (blank L).card) :
    40 ≤ ∑ x, (L x).card := by
  by_cases six : 6 ≤ (blank L).card
  · exact long40_of_six long ok six
  by_contra! low
  have s : (∑ x, (L x).card) = 39 := by have := long39 long ok; omega
  have t : (blank L).card = 5 := by omega
  let g := residual_of_layer ok
  exact EightDoubles.exclude39 long ok g (g.mass_eq.trans m) t
    (five39_limit long ok (by omega) s t) s

set_option synthInstance.maxSize 2048 in
theorem six127_limit (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 254) (t : (blank L).card = 6) : (once L).card ≤ 20 := by
  by_contra! large
  let g := residual_of_layer ok
  have edge := g.mass_eq.trans m
  have h := of_layer g ok
  have c := covers_blanks ok
  have p : (once L).card = 21 := by have := (h.reserve_caps c).1 t; omega
  have b : SixBudget g.graph L := ⟨h,c,t,p⟩
  have floor := long40_of_six long ok t.ge
  by_cases forty : (∑ x, (L x).card) = 40
  · exact TripleBlocks.forty127 long ok m forty (.inr ⟨t,p⟩)
  by_cases nextCount : (∑ x, (L x).card) = 41
  · exact SixBlanks.exclude41 long ok g b edge nextCount
  have small (z) : (L z).card ≤ 3 := by
    by_contra! high
    have := h.degree z
    have := min_five h.thin z
    have pos := card_pos.mpr (show (quads L).Nonempty from
      ⟨z,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)
    have bound := quad_charge h (by omega)
    rw [edge] at bound
    omega
  obtain ⟨T,sub,_,count,_⟩ := TripleWalks.support_profile h small (extra_weight L)
  have := card_le_card sub
  have := LowPairs.extra_support L
  exact SixBlanks.exclude42 ok g b edge (by omega)

def blankLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  fortyLimits A L m t p s ∧ (m ≤ 256 → s = 39 → t = 5 → p = 20) ∧
    (m = 254 → 5 ≤ t → 40 ≤ s) ∧ (m = 254 → t = 6 → p ≤ 20)

def SparseAfterBlankLimits : Prop := SparseWithLayer blankLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterBlankLimits.reduce (test : SparseAfterBlankLimits) : SparseAfterFortyLimits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,five39_limit long ok,five127_floor long ok,six127_limit long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_blank_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterBlankLimits)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_forty_limits G hk n h short (SparseAfterBlankLimits.reduce sparse) first second

end Erdos151
