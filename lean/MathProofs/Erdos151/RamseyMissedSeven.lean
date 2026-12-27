import MathProofs.Erdos151.RamseySevenExcess
import MathProofs.Erdos151.RamseyBlockSplit

/-! If a double misses the seven triples, its four neighbors among
the sevens rule out an isolated triple. The seven edges among the
triples then force a single complementary partition. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem block_private (h : Rows A L) {K : Label} (k : K.card = 3) :
    (once L).card + 3*(block L K).card ≤ 36 := by
  have three (y) (j : y ∈ block L K) := mem_triple.mp (block_sub k j)
  have one (y) (j : y ∈ once L) := mem_once.mp j
  have sep : Disjoint (once L) (block L K) := by
    apply disjoint_left.mpr
    intro y u v
    have := one y u
    have := three y v
    omega
  have line := side_sum_le h k (once L ∪ block L K) (by
    intro y j
    rcases mem_union.mp j with u|v
    · exact side_small K (one y u).le
    exact side_of_block v)
  rw [sum_union sep,sum_congr rfl one,sum_congr rfl three,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul] at line
  omega

private theorem MissedSeven.no_isolate (p : MissedSeven A L) (h : Rows A L)
    (d : (L x).card = 2) (zero : (neighborsIn A (triples L) x).card = 0)
    {y : Point} (i : y ∈ triples L) : 1 ≤ (neighborsIn A (triples L) y).card := by
  by_contra! none
  obtain ⟨j,four⟩ := p.double d zero
  have five := p.isolated i (by omega)
  let B := neighborsIn A (sevens A) x
  let C := neighborsIn A (sevens A) y
  have out : x ∉ B ∪ C := by
    intro m
    rcases mem_union.mp m with u|v
    · exact (mem_neighbors.mp u).2.ne rfl
    have := card_pos.mpr (show (neighborsIn A (triples L) x).Nonempty from
      ⟨y,mem_neighbors.mpr ⟨i,(mem_neighbors.mp v).2.symm⟩⟩)
    omega
  have sub : insert x (B ∪ C) ⊆ sevens A :=
    insert_subset j (union_subset (filter_subset _ _) (filter_subset _ _))
  have upper := card_le_card sub
  rw [card_insert_of_notMem out,p.count] at upper
  have common : B ∩ C ⊆ label A univ x y := by
    intro z u
    obtain ⟨a,b⟩ := mem_inter.mp u
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp a).2,(mem_neighbors.mp b).2⟩
  have ne : x ≠ y := by rintro rfl; have := mem_triple.mp i; omega
  have := LowPairs.common h.thin ne (mem_sevens.mp j).le ((p.six y).mp i).le (by decide)
  have := card_le_card common
  have := card_union_add_card_inter B C
  change 4 ≤ B.card at four
  change 5 ≤ C.card at five
  omega

private theorem MissedSeven.single (p : MissedSeven A L) (h : Rows A L)
    (d : (L x).card = 2) (zero : (neighborsIn A (triples L) x).card = 0)
    (size : (triples L).card = 7) {a : Point} (i : a ∈ triples L) :
    triples L ⊆ block L (L a) := by
  have two (z) (t : z ∈ triples L) : 2 ≤ (block L (L z)).card := by
    have sub := opposite_class h (mem_triple.mp t) (x := z) (mem_cls.mpr rfl)
    have := p.no_isolate h d zero t
    have := card_le_card sub
    have := card_pos.mpr (show (cls L (L z)).Nonempty from ⟨z,mem_cls.mpr rfl⟩)
    rw [block_size]
    omega
  intro b j
  by_contra out
  have full := two_blocks h size (by have := p.fourteen; omega) i j out
  exact two_large_blocks h size p.fourteen (mem_triple.mp i) (mem_triple.mp j)
    (block_disjoint out) full (two a i) (two b j)

theorem SevenExcess.missed_bound (p : SevenExcess A L) (h : Rows A L)
    {z : Point} (d : (L z).card = 2) (zero : (neighborsIn A (triples L) z).card = 0) :
    (∑ y, (L y).card) ≤ 40 ∧ (once L).card ≤ 15 := by
  have r := p.miss d zero
  obtain ⟨a,i⟩ := card_pos.mp (show 0 < (triples L).card by rw [p.size] <;> decide)
  have full := r.single h d zero p.size i
  have singles : (once L).card ≤ 15 := by
    have eq : block L (L a) = triples L := Subset.antisymm (block_sub (mem_triple.mp i)) full
    have := block_private h (mem_triple.mp i)
    rw [eq,p.size] at this
    omega
  refine ⟨?_,singles⟩
  let D := univ.filter fun y => (L y).card = 2 ∧ (neighborsIn A (triples L) y).card = 0
  have two (y) (j : y ∈ D) : (L y).card = 2 := (mem_filter.mp j).2.1
  have near (y) (j : y ∈ D) := r.double (two y j) (mem_filter.mp j).2.2
  -- Two vertices with four neighbors each among six sevens cannot
  -- be adjacent. All four neighbors of z therefore lie outside D.
  have sub : D ⊆ sevens A := fun y j => (near y j).1
  have four := (r.double d zero).2
  have sep : Disjoint D (neighborsIn A (sevens A) z) := by
    apply disjoint_left.mpr
    intro y i j
    have dis : Disjoint (neighborsIn A (sevens A) z) (neighborsIn A (sevens A) y) := by
      apply disjoint_left.mpr
      intro w u v
      exact h.thin.tf (mem_univ z) (mem_univ y) (mem_univ w)
        (mem_neighbors.mp j).2 (mem_neighbors.mp u).2 (mem_neighbors.mp v).2
    have bound := card_le_card (union_subset (show neighborsIn A (sevens A) z ⊆ sevens A
      from filter_subset _ _) (show neighborsIn A (sevens A) y ⊆ sevens A from filter_subset _ _))
    rw [card_union_of_disjoint dis,r.count] at bound
    have := (near y i).2
    omega
  have cap := card_le_card (union_subset sub
    (show neighborsIn A (sevens A) z ⊆ sevens A from filter_subset _ _))
  rw [card_union_of_disjoint sep,r.count] at cap
  have side (y) (j : y ∉ D) : OnSide (L y) (L a) := by
    by_cases one : (L y).card ≤ 1
    · exact side_small _ one
    by_cases t : (L y).card = 3
    · exact side_of_block (full (mem_triple.mpr t))
    have deg : 0 < (neighborsIn A (triples L) y).card := by
      by_contra! small
      exact j (mem_filter.mpr ⟨mem_univ _,by have := p.small y; omega,by omega⟩)
    obtain ⟨b,m⟩ := card_pos.mp deg
    exact side_opposite h (mem_neighbors.mp m).2 (full (mem_neighbors.mp m).1)
  have line := one_partition h (mem_triple.mp i) D side
  rw [sum_congr rfl two,sum_const,smul_eq_mul] at line
  omega

theorem SevenExcess.exception (p : SevenExcess A L) (h : Rows A L)
    {z : Point} (d : (L z).card = 2) (zero : (neighborsIn A (triples L) z).card = 0) :
    (∑ y, (L y).card) ≤ 44 ∧ (once L).card ≤ 15 := by
  obtain ⟨bound,small⟩ := p.missed_bound h d zero
  exact ⟨by omega,small⟩

end Erdos151.MarkSums.TripleBlocks
