import MathProofs.Erdos151.RamseyBlankBalance
import MathProofs.Erdos151.RamseyEightSides
import MathProofs.Erdos151.RamseyPairLoad

/-! With eight blanks a passing long layer needs forty incidences.
The argument uses the two-sided blank count and the common-neighbor
bound on the support. No restriction to a single edge count is needed. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {X : Point → Finset Point}

theorem nine_positive (h : Rows A L) (c : CoversBlanks A L)
    (t : (blank L).card = 8) (s : (∑ x, (L x).card) = 39) :
    9 ≤ (supportOf (fun x => extra (L x).card)).card := by
  have cap := (h.reserve_caps c).2.2 t
  have few : (once L).card ≤ 17 := by
    by_contra! many
    have := (h.eight_hits c t (by omega)).1
    have count := double_count L
    omega
  rw [LowPairs.extra_support,t]
  omega

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem long40_of_eight (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (t : (blank L).card = 8) : 40 ≤ ∑ x, (L x).card := by
  by_contra! small
  have low := long39 long ok
  have s : (∑ x, (L x).card) = 39 := by omega
  let g := residual_of_layer ok
  have h := of_layer g ok
  have c := covers_blanks ok
  have high : 80 ≤ weighted g.graph (fun x => extra (L x).card) := by
    have edge := eight_charge h c t
    have fee := uniform_fee h
    have lines := sum_nine ok g long s.le
    omega
  have total : (∑ x, extra (L x).card) = 13 := by rw [extra_weight,s,t]
  have upper := eight_sides h.thin total high (by
    intro x _
    have := min_five h.thin x
    have cap := h.degree x
    unfold extra
    omega) (by
    intro x _
    have := h.degree x
    have cap := h.thin.deg (mem_univ x)
    unfold extra
    omega)
  have := nine_positive h c t s
  omega

/-- Allow a long-row test to retain the shape of the labeled residual. -/
def SparseWithLayer
    (keep : SimpleGraph Point → (Point → Label) → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph 126 130 X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    39 ≤ (∑ x, (L x).card) →
    ((∑ x, (L x).card) ≤ 39 →
      NinePass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card)) →
    keep r.graph L (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    layerTest 9 6 30 118 134 X L false = false

/-- Restrict by the residual degree sum, blanks, singletons and incidences. -/
def SparseWithMass (keep : ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  SparseWithLayer (fun _ _ => keep)

def SparseWith (keep : ℕ → ℕ → ℕ → Prop) : Prop := SparseWithMass (fun _ => keep)

set_option synthInstance.maxSize 2048 in
theorem SparseWith.reduce {keep : ℕ → ℕ → ℕ → Prop} (test : SparseWith keep)
    (necessary : ∀ {X : Point → Finset Point} {L : Point → Label},
      (∀ a, 6 ≤ (row L a).card) → layerTest 9 6 30 118 134 X L false = true →
      keep (blank L).card (once L).card (∑ x, (L x).card)) : DeepSparse := by
  intro X r out L inv pass contacts floor nine
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (test X r out L inv pass contacts floor nine (necessary long ok))

/-- At 126–130 edges the 39-incidence test only remains below eight blanks. -/
def SparseAfterEight : Prop := SparseWith fun t _ s => t = 8 → 40 ≤ s

theorem SparseAfterEight.reduce (test : SparseAfterEight) : DeepSparse :=
  SparseWith.reduce (keep := fun t _ s => t = 8 → 40 ≤ s) test
    (fun {X L} long ok => long40_of_eight long ok)

end MarkSums
open MarkSums

theorem bound_from_sparse_eight {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : OrientedShortFrom 126)
    (sparse : SparseAfterEight) (first : EndpointTest 131 pairLoad131)
    (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_pair_load_tests G hk n h short (SparseAfterEight.reduce sparse) first second

end Erdos151
