import MathProofs.Erdos151.RamseyThreeMiss

/-! If a positive vertex misses the triples, there is no isolated
edge among them. The two center partitions cover every other label. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x : Point}

theorem Seven127.edge_hit (p : Seven127 A L) (pay : 0 < spare A L x)
    {u v : Point} (i : u ∈ triples L) (j : v ∈ triples L) (e : A.Adj u v)
    (l : (neighborsIn A (triples L) u).card = 1)
    (r : (neighborsIn A (triples L) v).card = 1) :
    A.Adj u x ∨ A.Adj v x := by
  by_contra! miss
  have dis : Disjoint (neighborsIn A univ u) (neighborsIn A univ v) :=
    disjoint_left.mpr fun z a b => p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ z)
      e (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
  have out : x ∉ neighborsIn A univ u ∪ neighborsIn A univ v := by
    intro m
    rcases mem_union.mp m with a|a
    · exact miss.1 (mem_neighbors.mp a).2
    exact miss.2 (mem_neighbors.mp a).2
  have cap := sum_le_sum_of_subset (f := spare A L)
    (subset_univ (insert x (neighborsIn A univ u ∪ neighborsIn A univ v)))
  rw [sum_insert out,sum_union dis,p.budget] at cap
  have left := spare_row p.rows p.edge u
  have right := spare_row p.rows p.edge v
  rw [l,mem_triple.mp i] at left
  rw [r,mem_triple.mp j] at right
  omega

theorem Seven127.missed_double (p : Seven127 A L) (two : (L x).card = 2)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) : NoPair A L := by
  intro u i v j e l r
  rcases p.edge_hit (double_spare p.rows two) i j e l r with a|a
  · exact miss ⟨u,mem_neighbors.mpr ⟨i,a.symm⟩⟩
  exact miss ⟨v,mem_neighbors.mpr ⟨j,a.symm⟩⟩

theorem Seven127.no_pair (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (big : 2 ≤ (L x).card) (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    NoPair A L := by
  intro u i v j e l r
  by_cases two : (L x).card = 2
  · exact p.missed_double two miss u i v j e l r
  have k : (L x).card = 3 := by have := p.small x; omega
  obtain ⟨d,a,ad⟩ := p.leaf_double many i l
  obtain ⟨f,b,bf⟩ := p.leaf_double many j r
  have first : (L d).card = 2 := (mem_filter.mp a).2
  have last : (L f).card = 2 := (mem_filter.mp b).2
  have sep := opposite_doubles p.rows i j e ad bf
  have bound := card_le_card (union_subset
    (near_triple p.rows (p.second (mem_triple.mpr k) miss first).1)
    (near_triple p.rows (p.second (mem_triple.mpr k) miss last).1))
  rw [card_union_of_disjoint sep,first,last,other_three k] at bound
  omega

theorem Seven127.centers (p : Seven127 A L) (many : 3 ≤ (twice L).card)
    (floor : 40 ≤ ∑ z, (L z).card) (big : 2 ≤ (L x).card)
    (miss : ¬ (neighborsIn A (triples L) x).Nonempty) :
    ∃ a b, Center A L a ∧ Center A L b ∧ b ∉ block L (L a) ∧
      ∀ z ≠ x, OnSide (L z) (L a) ∨ OnSide (L z) (L b) := by
  apply centers_of_miss p.rows p.size p.small (by omega) (p.no_pair many big miss) floor
  intro z hi ne
  by_contra! all
  have hit : (neighborsIn A (triples L) z).Nonempty := by
    by_contra no
    exact ne (p.unique many big miss hi no)
  obtain ⟨w,j⟩ := hit
  have i : x ∈ triples L := (all w j) ▸ (mem_neighbors.mp j).1
  have two : (L z).card = 2 := by
    by_contra bad
    have m : z ∈ triples L := mem_triple.mpr (by have := p.small z; omega)
    have e := (mem_neighbors.mp j).2
    rw [all w j] at e
    exact miss ⟨z,mem_neighbors.mpr ⟨m,e.symm⟩⟩
  have := (p.second i miss two).2
  have sub : neighborsIn A (triples L) z ⊆ {x} := fun y u => mem_singleton.mpr (all y u)
  have bound := card_le_card sub
  rw [card_singleton] at bound
  omega

end Erdos151.MarkSums.TripleBlocks
