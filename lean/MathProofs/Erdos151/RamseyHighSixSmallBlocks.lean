import MathProofs.Erdos151.RamseyHighSixOneBlock

/-! Two blocks covering the triples force two doubles with no triple neighbor. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.HighSix
open Frozen TripleBlocks

variable {A : SimpleGraph Point} {L : Point → Label} {x y z : Point} {K J : Label}

namespace Full
theorem off_double (p : HighSix.Profile A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L)
    (l : ¬ OnSide (L x) K) (r : ¬ OnSide (L x) J) :
    x ∈ twice L ∧ (neighborsIn A (triples L) x).card = 0 := by
  have lo : 1 < (L x).card := lt_of_not_ge (fun h => l (side_small _ h))
  have out : x ∉ triples L := by
    rw [← cover]
    exact fun i => (mem_union.mp i).elim (fun m => l (side_of_block m)) (fun m => r (side_of_block m))
  rw [mem_triple] at out
  refine ⟨mem_two.mpr (by have := p.small x; omega),?_⟩
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro z n
  obtain ⟨u,e⟩ := mem_neighbors.mp n
  rw [← cover] at u
  exact (mem_union.mp u).elim (fun m => l (side_opposite p.rows e m))
    (fun m => r (side_opposite p.rows e m))

theorem cover_mass (p : Full A L) (k : K.card = 3) (j : J.card = 3)
    (cover : block L K ∪ block L J = triples L) : 9 ≤ mass A (triples L) := by
  obtain ⟨x,_,l,r⟩ := p.escape k j 0
  obtain ⟨y,ne,a,b⟩ := p.escape k j x
  obtain ⟨u,z⟩ := off_double p.toProfile k j cover l r
  obtain ⟨v,w⟩ := off_double p.toProfile k j cover a b
  have drop : neighborsIn A (twice L) y ⊆ insert x (neighborsIn A ((twice L).erase x) y) := by
    intro t n
    by_cases h : t = x
    · exact mem_insert.mpr (.inl h)
    obtain ⟨i,e⟩ := mem_neighbors.mp n
    exact mem_insert.mpr (.inr (mem_neighbors.mpr ⟨mem_erase.mpr ⟨h,i⟩,e⟩))
  have := (card_le_card drop).trans (card_insert_le _ _)
  have := mass_erase A u
  have := mass_erase A (mem_erase.mpr ⟨ne,v⟩)
  have := p.toProfile.costs.2
  have := p.need x
  have := p.need y
  have := mem_two.mp u
  have := mem_two.mp v
  omega

theorem small_mass (p : Full A L) (small : ∀ x ∈ triples L, (block L (L x)).card ≤ 3) :
    mass A (triples L) ≤ 6 := by
  have cap (S : Finset Point) (size : S.card = 3) : mass A S ≤ 4 := by
    have := LowPairs.mass_bound p.rows.thin.tf S
    rw [size] at this
    omega
  by_contra! many
  obtain ⟨_,even⟩ := mass_even A (triples L)
  have find (S : Finset Point) (high : S.card < mass A S) :
      ∃ x ∈ S, 2 ≤ (neighborsIn A S x).card := by
    by_contra! no
    have s := sum_le_sum (s := S) fun z m => Nat.le_of_lt_succ (no z m)
    rw [sum_const,smul_eq_mul,mul_one] at s
    exact high.not_ge s
  obtain ⟨x,i,d⟩ := find (triples L) (by rw [p.six]; omega)
  have k := mem_triple.mp i
  have three : (block L (L x)).card = 3 := by
    have := small x i
    have := block_degree p.rows i
    omega
  let R := triples L \ block L (L x)
  have size : R.card = 3 := by
    unfold R
    rw [card_sdiff_of_subset (block_sub k),p.six,three]
  have eq : mass A (triples L) = mass A (block L (L x)) + mass A R :=
    block_split p.rows k _ (Subset.refl _) (block_sub k)
  have := cap _ three
  have := cap _ size
  obtain ⟨y,m,t⟩ := find R (by omega)
  obtain ⟨j,out⟩ := mem_sdiff.mp m
  have big : 3 ≤ (block L (L y)).card := by
    have sub : neighborsIn A R y ⊆ neighborsIn A (triples L) y := filter_subset_filter _ sdiff_subset
    have := card_le_card sub
    have := block_degree p.rows j
    omega
  have cover := eq_of_subset_of_card_le
    (union_subset (block_sub (L := L) k) (block_sub (mem_triple.mp j)))
    (by rw [card_union_of_disjoint (block_disjoint out),p.six,three]; omega)
  have := p.cover_mass k (mem_triple.mp j) cover
  omega

end Full

end Erdos151.MarkSums.HighSix
