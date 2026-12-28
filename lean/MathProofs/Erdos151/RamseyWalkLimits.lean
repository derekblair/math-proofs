import MathProofs.Erdos151.RamseyRareLimits
import MathProofs.Erdos151.RamseyWalkFortyFour

/-! The strengthened long test has excess at most five at the
126-edge floor, and at most four from 45 incidences onward.
Keep the graph restrictions even at smaller excess. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
namespace MarkSums
open Frozen TripleBlocks

variable {X : Point → Finset Point} {L : Point → Label}

set_option synthInstance.maxSize 2048 in
theorem no_six126 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true)
    (m : (∑ x, (X x).card) = 252)
    (e : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74) : False := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  obtain ⟨p,eq⟩ := WalkDeficit.triples_are_sixes h (g.mass_eq.trans m) e
  have upper := WalkDeficit.partition_ceiling h p eq
  have := forty_private long ok m (le_antisymm upper (long40_at126 long ok m))
  omega

def walkLimits (A : SimpleGraph Point) (L : Point → Label) (m t p s : ℕ) : Prop :=
  rareLimits A L m t p s ∧
  (m = 252 → s+2*t+p ≤ 73 ∧
    (s+2*t+p = 73 → s ≤ 44) ∧
    (5 ≤ (WalkDeficit.low A).card → ∀ y, ¬ WalkDeficit.tight A y) ∧
    (6 ≤ (WalkDeficit.low A).card → WalkDeficit.Balance A ∧
      12 ≤ mass A (sixes A) ∧ mass A (sixes A) ≤ 14)) ∧
  (∀ x ∈ sixes A, mass A (dual A univ x) = 166 →
    1782 + 2*(neighborsIn A (sevens A) x).card +
      2*(∑ y ∈ neighborsIn A univ x, WalkDeficit.bonus A y) ≤ 7*m + 2*(sevens A).card)

def SparseAfterWalks : Prop := SparseWithLayer walkLimits

set_option synthInstance.maxSize 2048 in
theorem SparseAfterWalks.reduce (test : SparseAfterWalks) : SparseAfterRare := by
  intro X r out L inv pass contacts floor nine previous
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have h := (of_layer r ok).thin
    refine ok.symm.trans (test X r out L inv pass contacts floor nine ⟨previous,?_,?_⟩)
    · intro m
      have cap := previous.2.1
      have ne : (∑ x, (L x).card) + 2*(blank L).card + (once L).card ≠ 74 :=
        no_six126 (fun a => (inv.1.1.1.1.1 a).1) ok m
      have eq := r.mass_eq.trans m
      refine ⟨by omega,fun e => (WalkDeficit.five (of_layer r ok) eq e).bound,
        WalkDeficit.no_tight h eq,?_⟩
      intro many
      have p := WalkDeficit.balance h (r.mass_eq.trans m) many
      exact ⟨p,p.twelve,p.fourteen⟩
    intro x i cut
    rw [← r.mass_eq]
    exact WalkDeficit.paid_walk h (mem_sixes.mp i) cut

end MarkSums
open MarkSums

theorem bound_from_walk_limits {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hk : G.CliqueFree 4) (n : 63 ≤ Fintype.card V) (h : H13 V)
    (short : GapPocketTest) (sparse : SparseAfterWalks)
    (first : EndpointAfterQuadReach) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T :=
  bound_from_rare_limits G hk n h short (SparseAfterWalks.reduce sparse) first second

end Erdos151
