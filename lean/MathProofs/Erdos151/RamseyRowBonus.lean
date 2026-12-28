import MathProofs.Erdos151.RamseyEndpointGainTwelve

/-! Count lost bonuses and tall-pair exceptions together. The net
gain is at least twelve, nine and five at 39, 40 and 41 incidences. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem pair_count (long : ∀ a, 6 ≤ (row L a).card) :
    36 + (longerRows L).card + (tall L).card ≤ ∑ x, (L x).card := by
  have each (a : Fin 6) (_ : a ∈ univ) :
      6 + (if a ∈ longerRows L then 1 else 0) +
        (if a ∈ tall L then 1 else 0) ≤ (row L a).card := by
    have := long a
    simp only [longerRows,tall,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← card_filter,filter_mem_eq_inter,univ_inter,Frozen.sum_rows] at total
  omega

theorem pair_charges (h : Rows A L) (p : PairFloors A L) (long : ∀ a, 6 ≤ (row L a).card) :
    15 + (∑ K ∈ pairs, pairLoss L K) ≤ (∑ K ∈ pairs, pairBonus L K) +
      (longerRows L).card.choose 2 + (tall L).card + (tall L).card.choose 2 := by
  let missed := fun a => (univ \ (row L a).biUnion L).image (fun b => ({a,b} : Label))
  have one (a) (i : a ∈ tall L) : (missed a).card ≤ 1 := by
    have large : 8 ≤ (row L a).card := (mem_filter.mp i).2
    have := h.marks _ (h.row_ind a)
    unfold missed
    apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  let bad := pairs.filter (fun K => pairBonus L K = 0)
  have sub : bad ⊆ (longerRows L).powersetCard 2 ∪ (tall L).biUnion missed := by
    intro K i
    obtain ⟨j,zero⟩ := mem_filter.mp i
    rcases bad_pair h p long j zero with u|⟨a,m,b,k,rfl⟩
    · exact mem_union_left _ u
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,m,mem_image.mpr ⟨b,k,rfl⟩⟩)
  have low := (card_le_card sub).trans (card_union_le _ _)
  rw [card_powersetCard] at low
  have := card_biUnion_le_card_mul (tall L) missed 1 one
  have upper : pairs.filter (fun K => K ⊆ tall L) ⊆ (tall L).powersetCard 2 := by
    intro K i
    obtain ⟨j,t⟩ := mem_filter.mp i
    exact mem_powersetCard.mpr ⟨t,(mem_powersetCard.mp j).2⟩
  have cap := card_le_card upper
  rw [card_powersetCard] at cap
  have each (K) (_ : K ∈ pairs) :
      1 + pairLoss L K ≤ pairBonus L K + (if pairBonus L K = 0 then 1 else 0) +
        (if K ⊆ tall L then 1 else 0) := by
    unfold pairLoss
    split_ifs <;> omega
  have total := sum_le_sum each
  simp only [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter] at total
  rw [show pairs.card = 15 by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]] at total
  unfold bad at low
  omega

private theorem small_pairs : ∀ u ≤ (5 : ℕ), ∀ v ≤ (2 : ℕ), ∀ n ≤ (5 : ℕ), u+v ≤ n → 2*v ≤ n →
    u.choose 2 + v + v.choose 2 ≤ n.choose 2 := by decide +kernel

theorem net_bonus (h : Rows A L) (p : PairFloors A L) (long : ∀ a, 6 ≤ (row L a).card)
    {n : ℕ} (s : (∑ x, (L x).card) = 36+n) (hi : n ≤ 5) :
    15 + (∑ K ∈ pairs, pairLoss L K) ≤ (∑ K ∈ pairs, pairBonus L K) + n.choose 2 := by
  have := pair_count long
  have := tall_count long
  have := small_pairs (longerRows L).card (by omega) (tall L).card (by omega) n hi
    (by omega) (by omega)
  have := pair_charges h p long
  omega

end Erdos151.MarkSums
