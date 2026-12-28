import MathProofs.Erdos151.RamseyEndpointGainNine
import MathProofs.Erdos151.RamseyLowWeight
import MathProofs.Erdos151.RamseyThreeSurplus

/-! At 39 incidences, all the long tests have exactly three blanks.
State the upper bound, leaving the matching lower bound to the
existing private count. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {X : Point → Finset Point} {L : Point → Label}

theorem twelve_budget {A : SimpleGraph Point} (h : Rows A L)
    (c : CoversBlanks A L) (p : PairFloors A L) (long : ∀ a, 6 ≤ (row L a).card)
    (s : (∑ x, (L x).card) = 39) :
    16*(blank L).card + 4*(∑ x, extraCost A L x) + blankLoad A L ≤
      28 + weighted A (fun x => extra (L x).card) := by
  have zero : (∑ K ∈ pairs, pairLoss L K) = 0 := by
    apply sum_eq_zero
    intro K i
    have notall : ¬ K ⊆ tall L := by
      intro sub
      have := card_le_card sub
      have := (mem_powersetCard.mp i).2
      have := tall_count long
      omega
    simp [pairLoss,notall]
  have lines := p.total
  have gain := twelve_bonuses h p long s
  have fee := charged_fee h
  have ld := loaded_ledger h
  have contacts := sum_le_sum (s := blank L) fun _ i => six_contacts c i
  rw [sum_const,smul_eq_mul,← row_contacts] at contacts
  omega

set_option synthInstance.maxSize 2048 in
theorem four_at_39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (s : (∑ x, (L x).card) = 39) :
    (blank L).card ≤ 4 := by
  let g := residual_of_layer ok
  have h := of_layer g ok
  have := twelve_budget h (covers_blanks ok) (pair_floors ok g) long s
  have top := weighted_bound h.thin.tf (fun x => extra (L x).card)
  rw [extra_weight,s] at top
  have high := h.blanks.excludes (ramsey_four _)
  by_contra! many
  have gap : ∀ t ≤ 8, 5 ≤ t → (39+t-34)^2 + 56 < 32*t := by decide +kernel
  have := gap (blank L).card (by omega) many
  omega

set_option synthInstance.maxSize 2048 in
theorem three_at_39 (long : ∀ a, 6 ≤ (row L a).card)
    (ok : layerTest 9 6 30 118 134 X L false = true) (s : (∑ x, (L x).card) = 39) :
    (blank L).card ≤ 3 := by
  have := four_at_39 long ok s
  by_contra! many
  have t : (blank L).card = 4 := by omega
  let g := residual_of_layer ok
  have h := of_layer g ok
  have := twelve_budget h (covers_blanks ok) (pair_floors ok g) long s
  obtain ⟨lo,hi⟩ := h.singleton_count
  have choices : (once L).card = 21 ∨ (once L).card = 22 ∨ (once L).card = 23 ∨
      (once L).card = 24 := by omega
  rcases choices with p|p|p|p
  · have := nine_doubles_weight h t p s
    omega
  · have := seven_doubles_weight h t p s
    omega
  · have := Low127.upper h t p s
    omega
  have := three_surplus h s (.inl ⟨t,p⟩)
  omega

def EndpointGainTest (e : ℕ) (xs : List Counts) : Prop :=
  ∀ (Y : Point → Finset Point) (r : ResidualGraph e e Y), ¬ Contains34 Y →
    ∀ M : Point → Label, PartnerInventory M (∑ i, (Y i).card) →
    ((blank M).card,(once M).card,∑ x, (M x).card) ∈ xs →
    Full39Shape M (blank M).card (once M).card (∑ x, (M x).card) →
    DegreeBudget r.graph M e → PairFloors r.graph M → RestorationBudget r.graph M →
    ((∑ x, (M x).card) = 39 → (blank M).card ≤ 3) →
    layerTest 9 6 30 118 134 Y M false = false

set_option synthInstance.maxSize 2048 in
theorem EndpointGainTest.reduce {e : ℕ} {xs : List Counts} (test : EndpointGainTest e xs) :
    EndpointDegrees e xs := by
  apply EndpointGain.reduce
  intro Y r out M inv listed shape degree p budget
  cases ok : layerTest 9 6 30 118 134 Y M false with
  | false => rfl
  | true =>
    have long (a) := (inv.1.1.1.1.1 a).1
    exact ok.symm.trans (test Y r out M inv listed shape degree p budget (three_at_39 long ok))

def gain131 := reach131.filter fun z => decide (z.2.2 = 39 → z.1 ≤ 3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem gain131_size : gain131.length = 24 ∧ gain131.Nodup := by decide +kernel

theorem reduce_gain131 (test : EndpointGainTest 131 gain131) : EndpointDegrees 131 reach131 := by
  apply EndpointGainTest.reduce
  intro Y r out M inv listed shape degree p budget restriction
  exact test Y r out M inv (List.mem_filter.mpr ⟨listed,decide_eq_true restriction⟩)
    shape degree p budget restriction

end Erdos151.MarkSums
