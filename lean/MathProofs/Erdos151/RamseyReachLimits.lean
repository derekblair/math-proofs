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
open Frozen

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
