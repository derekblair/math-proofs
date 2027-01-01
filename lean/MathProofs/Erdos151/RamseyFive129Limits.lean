import MathProofs.Erdos151.RamseyFive41Limits
import MathProofs.Erdos151.RamseyFiveHighDegrees

/-! At five blanks and at most forty incidences, extend the private
bound through 129 edges. Retain the contact and inventory restrictions
on the surviving long layers. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

set_option synthInstance.maxSize 2048 in
theorem five_through40 {X : Point → Finset Point} {L : Point → Label}
    (long : ∀ a, 6 ≤ (row L a).card) (ok : layerTest 9 6 30 118 134 X L false = true)
    (upper : (∑ x, (X x).card) ≤ 258) (t : (blank L).card = 5)
    (s : (∑ x, (L x).card) ≤ 40) : (once L).card ≤ 22 := by
  by_cases low : (∑ x, (X x).card) ≤ 256
  · exact five_through41 long ok low t (by omega)
  have := long39 long ok
  by_cases small : (∑ x, (L x).card) = 39
  · exact (private39 long ok small).1 t
  let g := residual_of_layer ok
  obtain ⟨_,even⟩ := mass_even g.graph univ
  rw [g.mass_eq] at even
  exact Five129.private40 long ok (by omega) t (by omega)

def five129Limits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  five41Limits A L m t p s ∧ (m ≤ 258 → t = 5 → s ≤ 40 → p ≤ 22) ∧
  (t = 5 → p = 23 → (twice L).Nonempty →
    links A (blank L) (triples L) ≤ 2 ∧
    ∀ x ∈ triples L, (neighborsIn A (triples L) x).card ≤ 1) ∧
  (23 ≤ p → 350 ≤ m + 2*s + 2*t → ∀ x, (L x).card ≤ 3) ∧
  (m = 258 → t = 5 → p = 23 → s = 41 → ∀ x, (neighborsIn A univ x).card = 5 →
    Center A L x ∧ ∀ y, Center A L y → y = x) ∧
  (m = 260 → t = 5 → p = 23 → 40 ≤ s → s ≤ 41 →
    ∀ x, (neighborsIn A univ x).card = 8 ↔ (L x).card ≤ 1) ∧
  (m = 260 → t = 5 → p = 23 → s = 41 →
    (triples L).card = 6 ∧ (∑ z, spare A L z) = 0 ∧
    ∀ x ∈ triples L, (neighborsIn A (triples L) x).card = 1)

def SparseAfterFive129Limits : Prop := SparseWithLayer five129Limits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterFive129Limits.reduce (test : SparseAfterFive129Limits) :
    SparseAfterFive41Limits := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    have h := of_layer r ok
    refine ok.symm.trans (test X r out L inv pass contacts floor nine
      ⟨previous,five_through40 long ok,?_,?_,?_,?_,?_⟩)
    · intro t p d
      exact ⟨Five129.contacts h t p d,Five129.matching h t p d⟩
    · intro p high
      exact Five129.high_small h p (by rw [r.mass_eq]; exact high)
    · intro m
      exact Five129.five_center h (r.mass_eq.trans m)
    · intro m
      let g := residual_of_layer ok
      exact Five129.outside_eight long ok g (g.mass_eq.trans m)
    · intro m
      exact Five129.perfect h (r.mass_eq.trans m)

end MarkSums
open MarkSums

theorem bound_from_five129_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterFive129Limits)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_five41_limits G hk n h short (SparseAfterFive129Limits.reduce sparse) first second

end Erdos151
