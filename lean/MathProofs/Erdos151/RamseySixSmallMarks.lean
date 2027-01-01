import MathProofs.Erdos151.RamseySixSmallPools

/-! Among distinct triples containing a fixed pair, at most two
can meet the same double. They must choose their remaining mark
from the two outside both pairs. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {K : Label} {d : Point}
  {R : Finset Point}

namespace Profile

theorem two_choices (p : HighSix.Profile A L) (k : K.card = 2)
    (sub : R ⊆ triples L) (inj : Set.InjOn L ↑R) (inside : ∀ z ∈ R, K ⊆ L z)
    (i : d ∈ twice L) : (neighborsIn A R d).card ≤ 2 := by
  let N := neighborsIn A R d
  have part : N ⊆ R := filter_subset _ _
  by_cases pos : N.Nonempty
  · obtain ⟨x,m⟩ := pos
    have inc := (inside x (part m)).trans (near_triple p.rows (mem_neighbors.mp m).2)
    have size : (other (L d) \ K).card = 2 := by
      rw [card_sdiff_of_subset inc,k,other,card_sdiff_of_subset (subset_univ _),
        card_univ,Fintype.card_fin,mem_two.mp i]
    have choices : N.image L ⊆ (other (L d) \ K).image (fun a => insert a K) := by
      intro J u
      obtain ⟨z,v,rfl⟩ := mem_image.mp u
      have t := inside z (part v)
      have three := mem_triple.mp (sub (part v))
      obtain ⟨a,q⟩ := card_pos.mp (show 0 < (L z \ K).card by
        rw [card_sdiff_of_subset t,three,k]; decide)
      obtain ⟨a₁,a₂⟩ := mem_sdiff.mp q
      refine mem_image.mpr ⟨a,mem_sdiff.mpr ⟨near_triple p.rows (mem_neighbors.mp v).2 a₁,a₂⟩,?_⟩
      exact eq_of_subset_of_card_le (insert_subset a₁ t)
        (by rw [card_insert_of_notMem a₂,k,three] <;> decide)
    have bound := (card_le_card choices).trans card_image_le
    have distinct : Set.InjOn L ↑N := fun _ a _ b => inj (part a) (part b)
    rw [card_image_of_injOn distinct,size] at bound
    exact bound
  exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp pos)).le.trans (Nat.zero_le _)

theorem four_available (p : HighSix.Profile A L)
    (one : ∀ z ∈ triples L, (neighborsIn A (triples L) z).card = 1)
    (k : K.card = 2) (sub : R ⊆ triples L) (size : R.card = 3)
    (inj : Set.InjOn L ↑R) (inside : ∀ z ∈ R, K ⊆ L z)
    {D : Finset Point} (dsub : D ⊆ twice L) (few : D.card ≤ 4)
    (cover : ∀ z ∈ R, neighborsIn A (twice L) z ⊆ D) : False := by
  have each (z) (i : z ∈ R) : 3 ≤ (neighborsIn A D z).card := by
    have eq : neighborsIn A (twice L) z = neighborsIn A D z := by
      refine Subset.antisymm ?_ (filter_subset_filter _ dsub)
      exact fun _ m => mem_neighbors.mpr ⟨cover z i m,(mem_neighbors.mp m).2⟩
    have need := p.demand (sub i)
    rw [one z (sub i),eq] at need
    omega
  have low := sum_le_sum each
  rw [sum_const,smul_eq_mul,size] at low
  change 3*3 ≤ links A R D at low
  have high := sum_le_sum (s := D) fun _ i => p.two_choices k sub inj inside (dsub i)
  rw [sum_const,smul_eq_mul] at high
  change links A D R ≤ D.card*2 at high
  rw [links_flip] at high
  omega

end Profile
end Erdos151.MarkSums.HighSix
