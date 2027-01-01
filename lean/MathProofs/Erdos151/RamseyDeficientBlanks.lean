import MathProofs.Erdos151.RamseySixFloor
import MathProofs.Erdos151.RamseyThreeSurplus
import MathProofs.Erdos151.RamseyTenPairs

/-! Degree deficits narrow the long-row test at 39 incidences.
The contact restriction for four blanks stops at 127 edges. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem deficient39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 256) (s : (∑ x, (L x).card) = 39) :
    ((∑ x, (X x).card) ≤ 254 → (blank L).card = 4 → (once L).card ≤ 23) ∧
    ((blank L).card = 5 → 20 ≤ (once L).card ∧ (once L).card ≤ 21) := by
  obtain ⟨four,five⟩ := three_surplus39 long ok s upper
  refine ⟨four,?_⟩
  intro t
  refine ⟨?_,five t⟩
  by_contra! few
  have := (of_layer (residual_of_layer ok) ok).singleton_count
  exact no_ten_doubles long ok upper s t (by omega)

def deficientPass (m t p s : ℕ) : Prop :=
  ((fortyPass m t p s ∧ (m = 252 → s = 40 → 2*t+p ≤ 31)) ∧ (6 ≤ t → 40 ≤ s)) ∧
  (m ≤ 256 → s = 39 → (m ≤ 254 → t = 4 → p ≤ 23) ∧ (t = 5 → 20 ≤ p ∧ p ≤ 21))

def SparseAfterDeficientBlanks : Prop := SparseWithMass deficientPass

set_option synthInstance.maxSize 2048 in
theorem SparseAfterDeficientBlanks.reduce (test : SparseAfterDeficientBlanks) :
    SparseAfterSixFloor := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,deficient39 long ok⟩)

end MarkSums
open MarkSums

theorem bound_from_deficient_blanks {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterDeficientBlanks)
    (first : EndpointTest 131 pairLoad131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_six_floor G hk n h short (SparseAfterDeficientBlanks.reduce sparse) first second

end Erdos151
