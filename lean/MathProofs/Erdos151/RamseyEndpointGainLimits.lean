import MathProofs.Erdos151.RamseyEndpointGain

/-! Add the fifteen gains before applying the exact identity for
blank contacts. The same estimate works at every incidence total. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

theorem PairFloors.total (p : PairFloors A L) :
    18 * (∑ x, copies (L x).card) + 2 * (∑ K ∈ pairs, pairBonus L K) ≤
      edgeTotal A L + 2 * (∑ x, copies (L x).card * (L x).card) + 3720 +
        2 * (∑ K ∈ pairs, pairLoss L K) := by
  have one (K) (i : K ∈ pairs) :
      18 * (∑ _x ∈ Frozen.inside L (univ \ K), 1) + 2 * pairBonus L K ≤
        mass A (Frozen.inside L (univ \ K)) +
          2 * (∑ x ∈ Frozen.inside L (univ \ K), (L x).card) + 248 + 2 * pairLoss L K := by
    have bound := (p K i).2
    unfold restoredOrder at bound
    rw [sum_const,smul_eq_mul,mul_one]
    omega
  have total := sum_le_sum one
  simp only [sum_add_distrib,← mul_sum,count_edges,count_vertices] at total
  have n : pairs.card = 15 := by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]
  simpa only [sum_const,smul_eq_mul,n,mul_one] using total

def RestorationBudget (A : SimpleGraph Point) (L : Point → Label) : Prop :=
  1040 + 18 * (blank L).card +
      2 * (gains A L + (∑ K ∈ pairs, pairBonus L K) + blankLoad A L) ≤
    28 * (∑ x, (L x).card) + weighted A (fun x => extra (L x).card) +
      mass A (blank L) + 2 * (∑ K ∈ pairs, pairLoss L K)

theorem PairFloors.budget (p : PairFloors A L) (h : Rows A L) :
    RestorationBudget A L := by
  have := p.total
  have := gain_fee h
  have := exact_ledger h
  have := blank_load_sum A L
  unfold RestorationBudget
  omega

def EndpointGain (e : ℕ) (xs : List Counts) : Prop :=
  ∀ (X : Point → Finset Point) (r : ResidualGraph e e X), ¬ Contains34 X →
    ∀ L : Point → Label, PartnerInventory L (∑ i, (X i).card) →
    ((blank L).card,(once L).card,∑ x, (L x).card) ∈ xs →
    Full39Shape L (blank L).card (once L).card (∑ x, (L x).card) →
    DegreeBudget r.graph L e → PairFloors r.graph L → RestorationBudget r.graph L →
    layerTest 9 6 30 118 134 X L false = false

set_option synthInstance.maxSize 2048 in
theorem EndpointGain.reduce {e : ℕ} {xs : List Counts} (test : EndpointGain e xs) :
    EndpointDegrees e xs := by
  intro X r out L inv listed shape degree
  cases ok : layerTest 9 6 30 118 134 X L false with
  | false => rfl
  | true =>
    have p : PairFloors r.graph L := pair_floors ok (residual_of_layer ok)
    exact ok.symm.trans (test X r out L inv listed shape degree p (p.budget (of_layer r ok)))

end Erdos151.MarkSums
