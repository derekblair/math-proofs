import MathProofs.Erdos151.RamseyEnd132Rows

/-! Each increment above row length six pays for a longer row or
a mark missed by an eight. At 40 incidences at least two sixes
earn the bonus against every other row. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.GoodSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {a b : Fin 6}

def good (L : Point → Label) := univ \ (longerRows L ∪ End132.missed L)

theorem many (h : Rows A L) (long : ∀ i, 6 ≤ (row L i).card)
    (s : (∑ x, (L x).card) ≤ 40) : 2 ≤ (good L).card := by
  have fee (i : Fin 6) (_ : i ∈ univ) :
      6 + (if i ∈ longerRows L then 1 else 0) +
        (if i ∈ tall L then 1 else 0) ≤ (row L i).card := by
    have := long i
    simp only [longerRows,tall,mem_filter,mem_univ,true_and]
    split_ifs <;> omega
  have count := sum_le_sum fee
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← card_filter,filter_mem_eq_inter,univ_inter,Frozen.sum_rows] at count
  have one (i) (m : i ∈ tall L) : (univ \ (row L i).biUnion L).card ≤ 1 := by
    have high : 8 ≤ (row L i).card := (mem_filter.mp m).2
    have := h.marks _ (h.row_ind i)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have cap : (End132.missed L).card ≤ (tall L).card * 1 :=
    card_biUnion_le_card_mul (tall L) (fun i => univ \ (row L i).biUnion L) 1 one
  have := card_union_le (longerRows L) (End132.missed L)
  rw [good,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

theorem six (long : ∀ i, 6 ≤ (row L i).card) (g : a ∈ good L) :
    (row L a).card = 6 := by
  have := long a
  by_contra ne
  exact (mem_sdiff.mp g).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by omega⟩))

private theorem bonus (h : Rows A L) (p : PairFloors A L)
    (long : ∀ i, 6 ≤ (row L i).card) (g : a ∈ good L) (ne : b ≠ a) :
    1 ≤ pairBonus L {b,a} := by
  by_contra! low
  have m : ({b,a} : Label) ∈ pairs :=
    mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩
  have am : a ∈ ({b,a} : Label) := by simp
  apply (mem_sdiff.mp g).2
  rcases bad_pair h p long m (by omega) with both|⟨i,t,j,u,eq⟩
  · exact mem_union_left _ ((mem_powersetCard.mp both).1 am)
  rw [eq,mem_insert,mem_singleton] at am
  rcases am with rfl|rfl
  · have := six long g
    have := (mem_filter.mp t).2
    omega
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,t,u⟩)

private theorem union_mass (h : Rows A L) (a b : Fin 6) :
    mass A (row L b ∪ row L a) ≤ 2*links A (row L a) (row L b) := by
  let R := row L b \ row L a
  have sub : R ⊆ row L b := sdiff_subset
  have cross := links_mono (G := A) (U := row L a) sub
  rw [links_flip A (row L b)] at cross
  have eq : R ∪ row L a = row L b ∪ row L a := by
    ext z
    simp only [R,mem_union,mem_sdiff]
    tauto
  have zero : mass A R = 0 := links_independent ((h.row_ind b).subset sub)
  have none : mass A (row L a) = 0 := links_independent (h.row_ind a)
  rw [← eq,links_join (show Disjoint R (row L a) from sdiff_disjoint),zero,none]
  omega

set_option maxHeartbeats 600000 in
theorem restored_lower (h : Rows A L) (long : ∀ i, 6 ≤ (row L i).card)
    (paid : ∀ z, (neighborsIn A univ z).card + max 1 (L z).card = 9)
    (p : PairFloors A L) (m : mass A univ = 264) (g : a ∈ good L) (ne : b ≠ a) :
    51 ≤ (∑ z, (L z).card) + links A (row L a) (row L b) := by
  let U := row L b ∪ row L a
  have cost (z) (i : z ∈ U) : (neighborsIn A univ z).card + (L z).card = 9 := by
    have pos : (L z).Nonempty := (mem_union.mp i).elim
      (fun j => ⟨b,(mem_filter.mp j).2⟩) (fun j => ⟨a,(mem_filter.mp j).2⟩)
    have := card_pos.mpr pos
    have := paid z
    omega
  have total := sum_congr rfl cost
  rw [sum_add_distrib,sum_const,smul_eq_mul] at total
  change links A U univ + _ = _ at total
  have count := sum_sdiff (f := fun z => (L z).card) (subset_univ U)
  have dis : Disjoint (univ \ U) U := sdiff_disjoint
  have cut := links_join (G := A) dis
  have deg := links_split (G := A) (U := U) dis
  rw [sdiff_union_of_subset (subset_univ U),m] at cut
  rw [sdiff_union_of_subset (subset_univ U),links_flip A U (univ \ U),links_self] at deg
  have cap := union_mass h a b
  have gain := bonus h p long g ne
  have loss : pairLoss L {b,a} = 0 := by
    have no : ¬ ({b,a} : Label) ⊆ tall L := by
      intro sub
      have := (mem_filter.mp (sub (by simp : a ∈ ({b,a} : Label)))).2
      have := six long g
      omega
    simp [pairLoss,no]
  have floor := (p {b,a} (mem_powersetCard.mpr ⟨subset_univ _,card_pair_eq_two_iff.mpr ne⟩)).2
  rw [loss,restoredOrder,row_complement,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at floor
  unfold U at total count cut deg
  omega

end Erdos151.MarkSums.GoodSix
