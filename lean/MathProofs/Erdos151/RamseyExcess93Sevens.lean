import MathProofs.Erdos151.RamseyExcess93Blocks
import MathProofs.Erdos151.RamseyExcess93Degrees
import MathProofs.Erdos151.RamseyLoss129Support

/-! A seventh six would need at least four contacts with the
triples. Outside these seven vertices every eight still requires
one contact, exceeding the available degree sum. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.Excess93
open Frozen WalkDeficit TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

theorem sixes_eq (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ y, (neighborsIn A univ y).card = 8 → 134 ≤ mass A (dual A univ y))
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74)
    (floor : 40 ≤ ∑ x, (L x).card) : sixes A = triples L := by
  have p := data h m excess
  have six (v) (i : v ∈ triples L) : (neighborsIn A univ v).card = 6 := by
    have := mem_triple.mp i
    have := h.degree v
    have := degrees h m cuts excess v
    omega
  have sub : triples L ⊆ sixes A := by
    intro v i
    exact mem_sixes.mpr (six v i)
  refine Subset.antisymm ?_ sub
  intro u j
  by_contra out
  let S := ({u} : Finset Point) ∪ triples L
  have dis : Disjoint {u} (triples L) := disjoint_singleton_left.mpr out
  have size : S.card = 7 := by
    unfold S
    rw [card_union_of_disjoint dis,card_singleton,p.size]
  have all (v) (i : v ∈ S) : (neighborsIn A univ v).card = 6 := by
    rcases mem_union.mp i with k|k
    · rw [mem_singleton.mp k,mem_sixes.mp j]
    exact six v k
  have full := sum_congr (s₁ := S) rfl all
  rw [incidence_flip,sum_const,smul_eq_mul,size] at full
  have used := sum_congr (s₁ := S) rfl fun v i =>
    (show loss A v = 2 by rw [loss,all v i])
  rw [sum_const,smul_eq_mul,size] at used
  have price (v) : loss A v ≤ 2*(if v ∈ S then 1 else 0) := by
    split
    next i => rw [loss,all v i] <;> decide
    next n =>
      have budget := sum_le_sum_of_subset (f := loss A) (subset_univ (insert v S))
      rw [sum_insert n,used,Loss129.loss_total h.thin m] at budget
      omega
  have capacity (z) : (∑ v ∈ neighborsIn A univ z, loss A v) ≤
      2*(neighborsIn A S z).card := by
    have t := sum_le_sum (s := neighborsIn A univ z) fun v _ => price v
    rwa [← mul_sum,restrict_count] at t
  have two (v) (i : v ∈ triples L) : 2 ≤ (neighborsIn A S v).card := by
    have := low_need h.thin m v (by rw [six v i]; decide)
    have := capacity v
    omega
  have first := sum_le_sum two
  rw [sum_const,smul_eq_mul,p.size] at first
  have extra := p.four floor out two
  have inside := links_add (G := A) (U := S) dis
  change links A S S = links A {u} S + links A (triples L) S at inside
  have split := links_split (G := A) (U := {u}) dis
  change links A {u} S = links A {u} {u} + links A {u} (triples L) at split
  have outside := sum_le_sum (s := univ \ S) fun z _ =>
    (show 1 ≤ (neighborsIn A S z).card by
      have := (Loss129.need h.thin m cuts z).1
      have := capacity z
      omega)
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),size,
    card_univ,Fintype.card_fin] at outside
  have := sum_sdiff (f := fun z => (neighborsIn A S z).card) (subset_univ S)
  unfold links at inside extra split
  omega

theorem two_sevens (h : Rows A L) (m : mass A univ = 258)
    (cuts : ∀ y, (neighborsIn A univ y).card = 8 → 134 ≤ mass A (dual A univ y))
    (excess : (∑ x, (L x).card) + 2*(blank L).card + (once L).card = 74)
    (floor : 40 ≤ ∑ x, (L x).card) : (sevens A).card = 2 := by
  have line (x) (_ : x ∈ (univ : Finset Point)) :
      loss A x = 2*(if x ∈ sixes A then 1 else 0) + (if x ∈ sevens A then 1 else 0) := by
    have := degrees h m cuts excess x
    simp only [loss,mem_sixes,mem_sevens]
    split_ifs <;> omega
  have total := sum_congr rfl line
  simp only [Loss129.loss_total h.thin m,sum_add_distrib,← mul_sum,← card_filter,
    filter_mem_eq_inter,univ_inter,sixes_eq h m cuts excess floor,(data h m excess).size] at total
  omega

end Erdos151.MarkSums.Excess93
