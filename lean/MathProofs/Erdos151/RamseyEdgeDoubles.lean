import MathProofs.Erdos151.RamseyFourDoubles

/-! On an isolated edge each end takes two doubles. A triple
cannot contain the labels of doubles assigned to opposite ends. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.TripleBlocks
open Frozen

variable {A : SimpleGraph Point} {L : Point → Label} {x y : Point}


theorem FourDoubles.edge (p : FourDoubles A L) (i : x ∈ triples L) (j : y ∈ triples L)
    (e : A.Adj x y) (l : (neighborsIn A (triples L) x).card = 1)
    (r : (neighborsIn A (triples L) y).card = 1) :
    twice L = neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y ∧
    ∀ S ⊆ twice L, ∀ K : Label, K.card = 3 → (∀ z ∈ S, L z ⊆ K) → S.card ≤ 2 := by
  let B := neighborsIn A (twice L) x
  let C := neighborsIn A (twice L) y
  have sub : B ∪ C ⊆ twice L := union_subset (filter_subset _ _) (filter_subset _ _)
  have dis : Disjoint B C := disjoint_left.mpr fun z u v =>
    p.rows.thin.tf (mem_univ _) (mem_univ _) (mem_univ z) e
      (mem_neighbors.mp u).2 (mem_neighbors.mp v).2
  have := card_le_card sub
  have eq := card_union_of_disjoint dis
  have lb : 2 ≤ B.card := p.leaf i l
  have lc : 2 ≤ C.card := p.leaf j r
  have := p.four
  have full := eq_of_subset_of_card_le sub (by omega)
  refine ⟨full.symm,?_⟩
  intro S inc K three inside
  rw [← full] at inc
  by_contra! big
  obtain ⟨d,u,no⟩ := not_subset.mp (show ¬ S ⊆ B from fun s => by have := card_le_card s; omega)
  obtain ⟨f,v,out⟩ := not_subset.mp (show ¬ S ⊆ C from fun s => by have := card_le_card s; omega)
  obtain ⟨hd,a⟩ := mem_neighbors.mp ((mem_union.mp (inc u)).resolve_left no)
  obtain ⟨hf,b⟩ := mem_neighbors.mp ((mem_union.mp (inc v)).resolve_right out)
  have sep := opposite_doubles p.rows i j e b a
  have count := card_le_card (union_subset (inside f v) (inside d u))
  rw [card_union_of_disjoint sep,show (L f).card = 2 from (mem_filter.mp hf).2,
    show (L d).card = 2 from (mem_filter.mp hd).2] at count
  omega

theorem near_triple (h : Rows A L) {z : Point} (e : A.Adj x z) : L z ⊆ other (L x) :=
  fun _ u => mem_other.mpr fun v => disjoint_left.mp (h.apart _ _ e) v u

theorem FourDoubles.joint (p : FourDoubles A L) (i : x ∈ triples L) (j : y ∈ triples L)
    (ne : x ≠ y) (l : (neighborsIn A (triples L) x).card = 1)
    (r : (neighborsIn A (triples L) y).card = 1)
    {z : Point} (k : z ∈ triples L) (a : A.Adj z x) (b : A.Adj z y) :
    3 ≤ (neighborsIn A (twice L) x ∪ neighborsIn A (twice L) y).card := by
  let D := neighborsIn A (twice L) x ∩ neighborsIn A (twice L) y
  have sub : insert z D ⊆ label A univ x y := by
    intro w u
    rcases mem_insert.mp u with rfl|v
    · exact mem_label.mpr ⟨mem_univ _,a.symm,b.symm⟩
    obtain ⟨s,t⟩ := mem_inter.mp v
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp s).2,(mem_neighbors.mp t).2⟩
  have out : z ∉ D := by
    intro v
    have two : (L z).card = 2 := (mem_filter.mp (mem_neighbors.mp (mem_inter.mp v).1).1).2
    have := mem_triple.mp k
    omega
  have le := card_le_card sub
  rw [card_insert_of_notMem out] at le
  have := LowPairs.common p.rows.thin ne (p.low i) (p.low j) (by omega)
  have := p.leaf i l
  have := p.leaf j r
  have eq := card_union_add_card_inter (neighborsIn A (twice L) x) (neighborsIn A (twice L) y)
  unfold D at le
  omega

end Erdos151.MarkSums.TripleBlocks
