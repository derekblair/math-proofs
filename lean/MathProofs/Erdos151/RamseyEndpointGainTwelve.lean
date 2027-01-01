import MathProofs.Erdos151.RamseyEndpointGainLimits

/-! At 39 incidences a pair with a six-row earns one edge unless
the other row has eight entries and misses the six-row. The row of
eight sees at least five marks, so it can miss at most one row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label}

def longerRows (L : Point → Label) :=
  univ.filter fun a => 7 ≤ (row L a).card

private theorem longer_count (long : ∀ a, 6 ≤ (row L a).card)
    (s : (∑ x, (L x).card) = 39) :
    (longerRows L).card + (tall L).card ≤ 3 := by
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

private theorem six_pair_bonus (h : Rows A L) (p : PairFloors A L)
    {a b : Fin 6} (ne : a ≠ b) (six : (row L b).card = 6)
    (zero : pairBonus L {a,b} = 0) :
    a ∈ tall L ∧ b ∈ univ \ (row L a).biUnion L := by
  have le := h.thin.cap _ (subset_univ _) (h.row_ind a)
  have upper := (p {a,b} (mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)).1
  have short : hasSixRow L {a,b} := ⟨a,b,ne,rfl,six⟩
  have low : restoredOrder L {a,b} < 25 := by
    by_contra! many
    have casesN : ∀ n < 29, 25 ≤ n →
        1 ≤ (if n = 26 then 1 else if n = 27 then 1
          else if n = 25 then 1 else DeepFloors.base n + 160 - 9*n) := by decide +kernel
    have pos := casesN _ upper many
    simp only [pairBonus,short,and_true,if_true] at zero
    omega
  rw [restoredOrder,TripleBlocks.row_complement,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at low
  have count := card_union_add_card_inter (row L a) (row L b)
  refine ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
  intro seen
  obtain ⟨x,i,j⟩ := mem_biUnion.mp seen
  have := card_pos.mpr (show (row L a ∩ row L b).Nonempty from
    ⟨x,mem_inter.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,j⟩⟩⟩)
  omega

theorem bad_pair (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) {K : Label} (i : K ∈ pairs)
    (zero : pairBonus L K = 0) :
    K ∈ (longerRows L).powersetCard 2 ∨
      ∃ a ∈ tall L, ∃ b ∈ univ \ (row L a).biUnion L, K = {a,b} := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp i).2
  by_cases small : (row L b).card = 6
  · have u := six_pair_bonus h p ne small zero
    exact .inr ⟨a,u.1,b,u.2,rfl⟩
  by_cases other : (row L a).card = 6
  · rw [pair_comm a b] at zero
    have u := six_pair_bonus h p ne.symm other zero
    exact .inr ⟨b,u.1,a,u.2,pair_comm a b⟩
  have := long a
  have := long b
  exact .inl (mem_powersetCard.mpr ⟨insert_subset (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,by omega⟩)),card_pair_eq_two_iff.mpr ne⟩)

theorem twelve_bonuses (h : Rows A L) (p : PairFloors A L)
    (long : ∀ a, 6 ≤ (row L a).card) (s : (∑ x, (L x).card) = 39) :
    12 ≤ ∑ K ∈ pairs, pairBonus L K := by
  let bad := pairs.filter fun K => pairBonus L K = 0
  let both := (longerRows L).powersetCard 2
  have count := longer_count long s
  have limit : bad.card ≤ 3 := by
    by_cases tallRow : (tall L).Nonempty
    · have := tall_count long
      obtain ⟨a,eq⟩ := card_eq_one.mp
        (show (tall L).card = 1 by have := card_pos.mpr tallRow; omega)
      let missing := univ \ (row L a).biUnion L
      have size : missing.card ≤ 1 := by
        have m : a ∈ tall L := by rw [eq]; simp
        have large : 8 ≤ (row L a).card := (mem_filter.mp m).2
        have := h.marks _ (h.row_ind a)
        unfold missing
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        omega
      have sub : bad ⊆ both ∪ missing.image (fun b => ({a,b} : Label)) := by
        intro K i
        obtain ⟨j,z⟩ := mem_filter.mp i
        rcases bad_pair h p long j z with u|⟨v,m,b,k,rfl⟩
        · exact mem_union_left _ u
        rw [eq,mem_singleton] at m
        subst v
        exact mem_union_right _ (mem_image.mpr ⟨b,k,rfl⟩)
      have le := (card_le_card sub).trans (card_union_le _ _)
      have imageLe : (missing.image (fun b => ({a,b} : Label))).card ≤ missing.card :=
        card_image_le
      have small : both.card ≤ 1 := by
        have t : ∀ n ≤ 2, Nat.choose n 2 ≤ 1 := by decide
        unfold both
        rw [card_powersetCard]
        exact t _ (by have := card_pos.mpr tallRow; omega)
      omega
    have sub : bad ⊆ both := by
      intro K i
      obtain ⟨j,z⟩ := mem_filter.mp i
      rcases bad_pair h p long j z with u|⟨a,m,_⟩
      · exact u
      exact (tallRow ⟨a,m⟩).elim
    apply (card_le_card sub).trans
    unfold both
    rw [card_powersetCard]
    have t : ∀ n ≤ 3, Nat.choose n 2 ≤ 3 := by decide
    exact t _ (by omega)
  have each (K) (_ : K ∈ pairs) :
      1 ≤ pairBonus L K + (if pairBonus L K = 0 then 1 else 0) := by split <;> omega
  have total := sum_le_sum each
  rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib,← card_filter,
    show pairs.card = 15 by rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]] at total
  unfold bad at limit
  omega

end Erdos151.MarkSums
