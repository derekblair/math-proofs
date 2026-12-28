import MathProofs.Erdos151.RamseyContactLimits
import MathProofs.Erdos151.RamseySixReachBound
import MathProofs.Erdos151.RamseyThreeObstruction

/-! In the sparse interval a long layer with five blanks and 39
incidences has at most twenty private vertices. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

set_option synthInstance.maxSize 2048 in
theorem five39_private {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 260) (t : (blank L).card = 5)
    (s : (∑ x, (L x).card) = 39) : (once L).card ≤ 20 := by
  by_contra! many
  have cap := (private39 long ok s).1 t
  by_cases last : (once L).card = 22
  · obtain ⟨_,_,p⟩ := three_charges long ok (residual_of_layer ok) t last s
    exact p.impossible
  exact SixPairs.exclude39 long ok upper t (by omega) s

set_option synthInstance.maxSize 2048 in
/-- At 39 incidences, five or more blanks leave two possible label
inventories, each confined to the top two sparse edge counts. -/
theorem five39_shapes {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 126 130 X) (many : 5 ≤ (blank L).card)
    (s : (∑ x, (L x).card) = 39) :
    ((∑ x, (X x).card) = 258 ∨ (∑ x, (X x).card) = 260) ∧
    (blank L).card = 5 ∧ (quads L).card = 0 ∧
    (((once L).card = 19 ∧ (twice L).card = 10 ∧ (triples L).card = 0) ∨
     ((once L).card = 20 ∧ (twice L).card = 8 ∧ (triples L).card = 1)) := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have t : (blank L).card = 5 := by
    by_contra ne
    have := long40_of_six long ok (by omega)
    omega
  have cap := five39_private long ok r.upper t s
  have small (v) : (L v).card ≤ 3 := by have := label_limit L v; omega
  have zero : (quads L).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v i
    have eq : (L v).card = 4 := (mem_filter.mp i).2
    have := small v
    omega
  refine ⟨?_,t,zero,?_⟩
  · obtain ⟨_,even⟩ := mass_even g.graph univ
    rw [g.mass_eq] at even
    have := r.lower
    have := r.upper
    by_cases first : (∑ x, (X x).card) = 252
    · have := long40_at126 long ok first
      omega
    by_cases m : (∑ x, (X x).card) = 254
    · have := five127_floor long ok m many
      omega
    by_cases m : (∑ x, (X x).card) = 256
    · have := five128_floor long ok m many
      omega
    omega
  · have := count_triples small
    have := exact_doubles h
    omega

def reachLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  contactLimits A L m t p s ∧ (t = 5 → s = 39 → p ≤ 20)

def SparseAfterReachLimits : Prop := SparseWithLayer reachLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterReachLimits.reduce (test : SparseAfterReachLimits) :
    SparseAfterContactLimits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,five39_private long ok r.upper⟩)

end MarkSums
open MarkSums

theorem bound_from_reach_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterReachLimits)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_contact_limits G hk n h short (SparseAfterReachLimits.reduce sparse) first second

end Erdos151
