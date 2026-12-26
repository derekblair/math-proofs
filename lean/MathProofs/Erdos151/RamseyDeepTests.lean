import MathProofs.Erdos151.RamseyComplementTriples

/-! Both tests below 131 edges now start at 126. The long test
also uses the new order-41 floor and the two four-mark bounds.
Only 33 and three triples remain at the endpoints. -/
open Finset
namespace Erdos151
open MarkSums

theorem ResidualGraph.at126 {lo hi : ℕ} {X : Point → Finset Point}
    (r : ResidualGraph lo hi X) : ResidualGraph 126 hi X := by
  have t := r.thin34.bound126 (by simp)
  rw [r.mass_eq] at t
  exact ⟨r.loopless,r.edge,t,r.upper,r.cap⟩

namespace MarkSums
open Frozen

def deep131 := belowSix.filter fun z => decide (39 ≤ z.2.2 ∧ z ≠ (5,24,39))
def deep132 : List Counts := [(2,24,40), (3,23,39), (3,24,39)]

theorem deep_sizes : deep131.length = 33 ∧ deep131.Nodup ∧ deep132.length = 3 ∧ deep132.Nodup :=
  by decide +kernel

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem table131 : ∀ z ∈ belowSix, (z.2.2 ≤ 39 → NinePass 262 z.1 z.2.1 z.2.2) →
    z ≠ (5,24,39) → z ∈ deep131 := by
  unfold NinePass nineRate
  decide +kernel

theorem table132 : ∀ z ∈ at132, (z.2.2 ≤ 39 → NinePass 264 z.1 z.2.1 z.2.2) →
    z ∈ deep132 := by
  unfold NinePass nineRate
  decide +kernel

variable {X : Point → Finset Point} {L : Point → Label}

theorem listed_deep131 (m : (∑ x, (X x).card) = 262) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ deep131 := by
  apply table131 _ (listed_belowSix m long ok)
  · intro s
    rw [← m]
    exact nine_necessary long s ok
  intro eq
  have t : (blank L).card = 5 := congrArg Prod.fst eq
  have p : (once L).card = 24 := congrArg Prod.fst (congrArg Prod.snd eq)
  have s : (∑ x, (L x).card) = 39 := congrArg Prod.snd (congrArg Prod.snd eq)
  exact no_full39 long ok m t p s

theorem listed_deep132 (m : (∑ x, (X x).card) = 264) (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) :
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ deep132 := by
  apply table132 _ (listed132 m long ok)
  intro s
  rw [← m]
  exact nine_necessary long s ok

def DeepSparse : Prop :=
  ∀ X : Point → Finset Point, ResidualGraph 126 130 X → ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    Pass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    ContactPass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card) →
    326 ≤ (∑ x, (X x).card) + 2 * (∑ x, (L x).card) →
    ((∑ x, (L x).card) ≤ 39 →
      NinePass (∑ x, (X x).card) (blank L).card (once L).card (∑ x, (L x).card)) →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem DeepSparse.reduce (test : DeepSparse) : Test 125 130 := by
  intro X r out L inv pass
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    have thin := rebuild_thin ok (residual_of_layer ok)
    have floor := thin.bound169 (by simp)
    rw [root_mass _ thin] at floor
    exact ok.symm.trans (test X r.at126 out L inv pass (contact_necessary active_inputs ok)
      (by omega) (fun s => nine_necessary long s ok))

end MarkSums

theorem bound_from_126_tests {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (short : OrientedShortFrom 126)
    (sparse : DeepSparse) (first : EndpointTest 131 deep131) (second : EndpointTest 132 deep132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  refine bound_from_125_tests G hk n h (fun X r => short X r.at126) sparse.reduce ?_ ?_
  · intro X r out L inv _
    cases ok : layerTest 9 6 30 118 134 X L false with
    | false => rfl
    | true =>
      have long (i) := (inv.1.1.1.1.1 i).1
      exact ok.symm.trans (first X r out L inv (listed_deep131 (le_antisymm r.upper r.lower) long ok))
  intro X r out L inv _
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have long (i) := (inv.1.1.1.1.1 i).1
    exact ok.symm.trans (second X r out L inv (listed_deep132 (le_antisymm r.upper r.lower) long ok))

end Erdos151
