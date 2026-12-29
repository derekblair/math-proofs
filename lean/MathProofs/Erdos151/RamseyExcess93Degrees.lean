import MathProofs.Erdos151.RamseyExcess93Rows
import MathProofs.Erdos151.RamseyFive129Distance

/-! A five would spend one of the two spare units itself.
The six triples would then have to supply at least 36 contacts,
while their degrees would add to at most 35. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Excess93
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

private theorem no_five (p : Data A L) (m : mass A univ = 258)
    (cuts : ∀ y, (neighborsIn A univ y).card = 8 → 134 ≤ mass A (dual A univ y))
    (x : Point) (five : (neighborsIn A univ x).card = 5) : False := by
  have h := p.rows
  have small := single_le_sum (s := univ) (f := spare A L) (fun _ _ => Nat.zero_le _)
    (mem_univ x)
  rw [p.total,spare,five] at small
  have i : x ∈ triples L := by
    by_contra out
    rw [if_neg out] at small
    omega
  have unit : spare A L x = 1 := by rw [spare,five,if_pos i]
  have few (z) (out : x ∉ neighborsIn A univ z) :
      (∑ y ∈ neighborsIn A univ z, spare A L y) ≤ 1 := by
    have budget := sum_le_sum_of_subset (f := spare A L)
      (subset_univ (insert x (neighborsIn A univ z)))
    rw [sum_insert out,unit,p.total] at budget
    omega
  have large : 1 < (neighborsIn A (triples L) x).card := by
    by_contra! one
    have := Five129.spare_need h m five one
    have := few x (fun j => (mem_neighbors.mp j).2.ne rfl)
    omega
  have hit (z : Point) : 1 ≤ (neighborsIn A (triples L) z).card := by
    by_contra! none
    have out : x ∉ neighborsIn A univ z := by
      intro j
      have := card_pos.mpr (show (neighborsIn A (triples L) z).Nonempty from
        ⟨x,mem_neighbors.mpr ⟨i,(mem_neighbors.mp j).2⟩⟩)
      omega
    have each (y) (j : y ∈ neighborsIn A univ z) : loss A y ≤ spare A L y := by
      have no : y ∉ triples L := by
        intro k
        have := card_pos.mpr (show (neighborsIn A (triples L) z).Nonempty from
          ⟨y,mem_neighbors.mpr ⟨k,(mem_neighbors.mp j).2⟩⟩)
        omega
      rw [loss,spare,if_neg no] <;> omega
    have := sum_le_sum each
    have := (Loss129.need h.thin m cuts z).1
    have := few z out
    omega
  have cap (y) (j : y ∈ triples L) : (neighborsIn A univ y).card ≤ 6 := by
    have := h.degree y
    have := mem_triple.mp j
    omega
  have upper := sum_lt_sum cap ⟨x,i,by omega⟩
  rw [incidence_flip,sum_const,smul_eq_mul,p.size] at upper
  have inside := sum_lt_sum (s := triples L) (fun y _ => hit y) ⟨x,i,large⟩
  rw [sum_const,smul_eq_mul,p.size] at inside
  have outside := sum_le_sum (s := univ \ triples L) fun y _ => hit y
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),p.size,
    card_univ,Fintype.card_fin] at outside
  have := sum_sdiff (f := fun z => (neighborsIn A (triples L) z).card) (subset_univ (triples L))
  obtain ⟨_,even⟩ := mass_even A (triples L)
  unfold mass at even
  omega

theorem degrees (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ y, (neighborsIn A univ y).card = 8 → 134 ≤ mass A (dual A univ y))
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74) :
    ∀ x, 6 ≤ (neighborsIn A univ x).card := by
  intro x
  by_contra! low
  have := min_five h.thin x
  exact no_five (data h m excess) m cuts x (by omega)

end Erdos151.MarkSums.Excess93
