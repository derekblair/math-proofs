import MathProofs.Erdos151.RamseyHighSixSmallBlocks

/-! With no large block the triples induce a matching with no repeated label. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem matching (p : Full A L) (small : ∀ x ∈ triples L, (block L (L x)).card ≤ 3) :
    (∀ x ∈ triples L, (neighborsIn A (triples L) x).card = 1) ∧
    (∀ x ∈ triples L, ∀ y ∈ triples L, L x = L y → x = y) := by
  have few := p.small_mass small
  have two (x) (i : x ∈ triples L) : (block L (L x)).card ≤ 2 := by
    by_contra! big
    have k := mem_triple.mp i
    have z : mass A (triples L \ block L (L x)) = 0 := by
      apply sum_eq_zero
      intro y m
      obtain ⟨j,out⟩ := mem_sdiff.mp m
      have a := p.pair_bound few k (mem_triple.mp j)
      rw [card_union_of_disjoint (block_disjoint out)] at a
      have := block_degree p.rows j
      have sub : neighborsIn A (triples L \ block L (L x)) y ⊆ neighborsIn A (triples L) y :=
        filter_subset_filter _ sdiff_subset
      have := card_le_card sub
      omega
    have eq := block_split p.rows k (triples L) (Subset.refl _) (block_sub k)
    have cap := LowPairs.mass_bound p.rows.thin.tf (block L (L x))
    rw [show (block L (L x)).card = 3 by have := small x i; omega] at cap
    have := p.toProfile.costs.2
    omega
  have one (x) (i : x ∈ triples L) : (neighborsIn A (triples L) x).card = 1 := by
    have cap (y) (m : y ∈ triples L) : (neighborsIn A (triples L) y).card ≤ 1 := by
      have := block_degree p.rows m
      have := two y m
      omega
    by_contra ne
    have s := sum_lt_sum cap ⟨x,i,lt_of_le_of_ne (cap x i) ne⟩
    rw [sum_const,smul_eq_mul,p.six] at s
    change mass A (triples L) < 6*1 at s
    have := p.toProfile.costs.2
    omega
  refine ⟨one,?_⟩
  intro x i y _ eq
  have a : x ∈ cls L (L x) := mem_cls.mpr rfl
  have b := card_le_card (opposite_class p.rows (mem_triple.mp i) a)
  rw [one x i] at b
  have t := two x i
  rw [block_size] at t
  exact card_le_one_iff.mp (show (cls L (L x)).card ≤ 1 by omega) a (mem_cls.mpr eq.symm)

theorem missing (p : HighSix.Profile A L) (one : ∀ x ∈ triples L, (neighborsIn A (triples L) x).card = 1)
    (a : Fin 6) : ((triples L).filter fun x => a ∉ L x).card ≤ 3 := by
  let S := (triples L).filter fun x => a ∉ L x
  let R := triples L \ S
  have sub : S ⊆ triples L := filter_subset _ _
  have left (x) (i : x ∈ S) : (neighborsIn A R x).card = 1 := by
    have j := sub i
    have eq : neighborsIn A R x = neighborsIn A (triples L) x := by
      refine Subset.antisymm (filter_subset_filter _ sdiff_subset) ?_
      intro y m
      obtain ⟨t,e⟩ := mem_neighbors.mp m
      have c : x ∈ cls L (L x) := mem_cls.mpr rfl
      have lab := mem_cls.mp (opposite_class p.rows (mem_triple.mp j) c m)
      have h : a ∈ L y := by rw [lab,mem_other]; exact (mem_filter.mp i).2
      exact mem_neighbors.mpr ⟨mem_sdiff.mpr ⟨t,fun v => (mem_filter.mp v).2 h⟩,e⟩
    rw [eq,one x j]
  have right (x) (i : x ∈ R) : (neighborsIn A S x).card ≤ 1 :=
    (card_le_card (filter_subset_filter (A.Adj x) sub)).trans (one x (mem_sdiff.mp i).1).le
  have r := sum_le_sum right
  rw [sum_const,smul_eq_mul,mul_one] at r
  change links A R S ≤ R.card at r
  rw [links_flip,links,sum_congr (s₁ := S) rfl left,sum_const,smul_eq_mul,mul_one] at r
  have size : R.card + S.card = 6 := (card_sdiff_add_card_eq_card sub).trans p.six
  change S.card ≤ 3
  omega

end Full

end Erdos151.MarkSums.HighSix
