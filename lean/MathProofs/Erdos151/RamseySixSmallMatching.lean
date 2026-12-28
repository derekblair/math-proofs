import MathProofs.Erdos151.RamseySixSmallMarks

/-! In a matching of distinct triple labels a double meeting three
triples splits the matching into two sets of three. The triples on
one side reserve at least four doubles. The other side needs five. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label}

namespace Profile

theorem no_matching (p : HighSix.Profile A L)
    (one : ∀ z ∈ triples L, (neighborsIn A (triples L) z).card = 1)
    (inj : Set.InjOn L ↑(triples L)) : False := by
  have six : mass A (triples L) = 6 := by
    rw [mass,sum_congr (s₁ := triples L) rfl one,sum_const,smul_eq_mul,mul_one,p.six]
  obtain ⟨d,j,many⟩ := Full.popular p six.le
  let S := neighborsIn A (triples L) d
  let R := triples L \ S
  have sub : S ⊆ triples L := filter_subset _ _
  have rsub : R ⊆ triples L := sdiff_subset
  have omitMark (a) (m : a ∈ L d) : S = (triples L).filter fun z => a ∉ L z := by
    refine eq_of_subset_of_card_le ?_ ((Full.missing p one a).trans many)
    intro z i
    exact mem_filter.mpr ⟨sub i,fun n => disjoint_left.mp
      (p.rows.apart _ _ (mem_neighbors.mp i).2) m n⟩
  have inside (z) (i : z ∈ R) : L d ⊆ L z := by
    intro a m
    by_contra n
    exact (mem_sdiff.mp i).2 (by rw [omitMark a m]; exact mem_filter.mpr ⟨rsub i,n⟩)
  have size : R.card = 3 := by
    obtain ⟨a,m⟩ := card_pos.mp (show 0 < (L d).card by rw [mem_two.mp j]; decide)
    have cap : S.card ≤ 3 := by rw [omitMark a m]; exact Full.missing p one a
    have sum : R.card + S.card = 6 := (card_sdiff_add_card_eq_card sub).trans p.six
    change 3 ≤ S.card at many
    omega
  change 3 ≤ S.card at many
  obtain ⟨x,i,y,k,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let B := neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y
  have bsub : B ⊆ twice L := union_subset (filter_subset _ _) (filter_subset _ _)
  have few : (twice L \ B).card ≤ 4 := by
    rw [card_sdiff_of_subset bsub,p.eight]
    have bound := p.pool_union (sub i) (sub k) ne
    rw [one x (sub i),one y (sub k)] at bound
    unfold B
    omega
  apply p.four_available (D := twice L \ B) one (mem_two.mp j) rsub size
    (fun _ a _ b => inj (rsub a) (rsub b)) inside sdiff_subset few
  intro z u f v
  obtain ⟨m,e⟩ := mem_neighbors.mp v
  have miss {w} (h : w ∈ S) (n : f ∈ neighborsIn A (twice L) w) : False := by
    have sep : Disjoint (L d) (L f) := (p.rows.apart _ _ e).mono_left (inside z u)
    have bound := card_le_card (union_subset
      (near_triple p.rows (mem_neighbors.mp h).2.symm) (near_triple p.rows (mem_neighbors.mp n).2))
    rw [card_union_of_disjoint sep,mem_two.mp j,mem_two.mp m,other_three (mem_triple.mp (sub h))]
      at bound
    omega
  exact mem_sdiff.mpr ⟨m,fun t => (mem_union.mp t).elim (miss i) (miss k)⟩

theorem three_block (p : HighSix.Profile A L) :
    ∃ x ∈ triples L, 3 ≤ (block L (L x)).card := by
  by_contra! small
  have cap (y) (m : y ∈ triples L) : (neighborsIn A (triples L) y).card ≤ 1 := by
    have := block_degree p.rows m
    have := small y m
    omega
  have one (z) (i : z ∈ triples L) : (neighborsIn A (triples L) z).card = 1 := by
    by_contra ne
    have s := sum_lt_sum cap ⟨z,i,lt_of_le_of_ne (cap z i) ne⟩
    rw [sum_const,smul_eq_mul,p.six] at s
    change mass A (triples L) < 6*1 at s
    have := p.costs.2
    omega
  apply p.no_matching one
  intro x i y _ eq
  have a : x ∈ cls L (L x) := mem_cls.mpr rfl
  have b := card_le_card (opposite_class p.rows (mem_triple.mp i) a)
  rw [one x i] at b
  have t := small x i
  rw [block_size] at t
  exact card_le_one_iff.mp (show (cls L (L x)).card ≤ 1 by omega) a (mem_cls.mpr eq.symm)

end Profile
end Erdos151.MarkSums.HighSix
