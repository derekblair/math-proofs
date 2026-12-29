import MathProofs.Erdos151.RamseyCharges95

/-! Each double pays once, and a row of length eight can miss
at most one mark. The total gain contradicts the five-blank budget. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen WalkDeficit

variable {A : SimpleGraph Point} {L : Point → Label}

namespace Charges95

private theorem intersections (small : ∀ x, (L x).card ≤ 2) :
    (∑ K ∈ pairs, hits L K) ≤ ∑ x, extra (L x).card := by
  simp only [hits,card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  have sub : pairs.filter (fun K => K ⊆ L x) ⊆ (L x).powersetCard 2 := by
    intro K i
    obtain ⟨j,m⟩ := mem_filter.mp i
    exact mem_powersetCard.mpr ⟨m,(mem_powersetCard.mp j).2⟩
  apply (card_le_card sub).trans
  rw [card_powersetCard]
  exact (show ∀ i ≤ 2, Nat.choose i 2 ≤ extra i by decide) _ (small x)

private theorem cap (U : Finset Label) :
    (∑ K ∈ pairs, if K ∈ U then 1 else 0) ≤ U.card := by
  rw [← card_filter]
  exact card_le_card fun _ i => (mem_filter.mp i).2

private theorem fee (h : Rows A L) (long : ∀ a, 6 ≤ (row L a).card)
    (s : (∑ x, (L x).card) = 40) :
    4*((longerRows L).powersetCard 2).card +
      2*((univ \ longerRows L).powersetCard 2).card +
      4*((tall L).biUnion (missing L)).card + 2*((tall L).powersetCard 2).card ≤ 26 := by
  have one (a) (i : a ∈ tall L) : (missing L a).card ≤ 1 := by
    have large : 8 ≤ (row L a).card := (mem_filter.mp i).2
    have := h.marks _ (h.row_ind a)
    unfold missing
    apply card_image_le.trans
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have miss := card_biUnion_le_card_mul (tall L) (missing L) 1 one
  have each (a : Fin 6) (_ : a ∈ univ) :
      6 + (if a ∈ longerRows L then 1 else 0) + (if a ∈ tall L then 1 else 0) =
        (row L a).card := by
    have := long a
    have := h.thin.cap _ (subset_univ _) (h.row_ind a)
    simp only [longerRows,tall,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have count := sum_congr rfl each
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← card_filter,filter_mem_eq_inter,univ_inter,Frozen.sum_rows,s] at count
  have sub : tall L ⊆ longerRows L := by
    intro a m
    have high : 8 ≤ (row L a).card := (mem_filter.mp m).2
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have := card_le_card sub
  have finite : ∀ u ≤ (4 : ℕ), ∀ v ≤ (2 : ℕ), u+v = 4 → v ≤ u →
      4*u.choose 2 + 2*(6-u).choose 2 + 4*v + 2*v.choose 2 ≤ 26 := by decide
  have := finite (longerRows L).card (by omega) (tall L).card (by omega) (by omega) (by omega)
  simp only [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem net (h : Rows A L) (p : PairFloors A L) (long : ∀ a, 6 ≤ (row L a).card)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 5) (n : (once L).card = 18) :
    12 + (∑ K ∈ pairs, pairLoss L K) ≤ ∑ K ∈ pairs, bonus95 L K := by
  have total := sum_le_sum (each h p long)
  simp only [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,
    show pairs.card = 15 by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]] at total
  have hit := intersections (small_labels (L := L) (by omega))
  rw [extra_weight,s,t] at hit
  have := cap ((longerRows L).powersetCard 2)
  have := cap ((univ \ longerRows L).powersetCard 2)
  have := cap ((tall L).biUnion (missing L))
  have := cap ((tall L).powersetCard 2)
  have := fee h long s
  omega

end Charges95

theorem no_five130 (h : Rows A L) (p : PairFloors A L) (q : Floors95 A L)
    (long : ∀ a, 6 ≤ (row L a).card) (m : mass A univ = 260)
    (low : ∀ x, 2 ≤ ∑ y ∈ neighborsIn A univ x, loss A y)
    (s : (∑ x, (L x).card) = 40) (t : (blank L).card = 5) : False := by
  have n : (once L).card = 18 := by
    have := private18_130 h p long m low s t
    have := h.singleton_count.1
    omega
  exact (not_lt_of_ge (Charges95.net h p long s t n)) (q.limit h m low s t n)

end Erdos151.MarkSums
