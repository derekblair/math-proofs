import MathProofs.Erdos151.RamseyFive127Limits
import MathProofs.Erdos151.RamseyQuadReachWeight

/-! Keep the three triples and three doubles in both tests that
include the full private groups at 39 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

def Full39Shape (L : Point → Label) (t p s : ℕ) : Prop :=
  t = 4 → p = 24 → s = 39 →
    (quads L).card = 0 ∧ (triples L).card = 3 ∧ (twice L).card = 3

set_option synthInstance.maxSize 2048 in
theorem full39_shape {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true) :
    Full39Shape L (blank L).card (once L).card (∑ x, (L x).card) := by
  intro t p s
  let g := residual_of_layer ok
  have h := of_layer g ok
  have need := gain39 long ok g s
  have contacts := sum_le_sum (s := blank L) fun _ i => six_contacts (covers_blanks ok) i
  rw [sum_const,smul_eq_mul,← row_contacts] at contacts
  have zero : (quads L).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x i
    exact QuadReach.exclude h t p s (by omega) i
  have := SixBlanks.count_large h
  have := exact_doubles h
  exact ⟨zero,by omega,by omega⟩

def quadReachLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  five127Limits A L m t p s ∧ Full39Shape L t p s

def SparseAfterQuadReach : Prop := SparseWithLayer quadReachLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterQuadReach.reduce (test : SparseAfterQuadReach) :
    SparseAfterFive127Limits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,full39_shape long ok⟩)

def EndpointAfterQuadReach : Prop :=
  ∀ X : Point → Finset Point, ResidualGraph 131 131 X → ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ reach131 →
    Full39Shape L (blank L).card (once L).card (∑ x, (L x).card) →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem EndpointAfterQuadReach.reduce (test : EndpointAfterQuadReach) :
    EndpointTest 131 reach131 := by
  intro X r out L inv listed
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test X r out L inv listed (full39_shape long ok))

end MarkSums
open MarkSums

theorem bound_from_quad_reach {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterQuadReach)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_five127_limits G hk n h short (SparseAfterQuadReach.reduce sparse)
    (EndpointAfterQuadReach.reduce first) second

end Erdos151
