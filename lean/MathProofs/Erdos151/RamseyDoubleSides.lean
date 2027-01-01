import MathProofs.Erdos151.RamseyLowPairs

/-! Split seven doubles according to which of two triples they meet.
A walk through a double consumes a common neighbor. When the triples
are adjacent there is one less available across their two sides. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.DoubleSides

variable {A : SimpleGraph Point} {D S Z : Finset Point} {x y : Point} {i j : ℕ}

theorem side_ind (tf : TriangleFreeOn A univ) (D : Finset Point) (x : Point) :
    Independent A (neighborsIn A D x) :=
  (neighbors_independent tf (mem_univ x)).subset (filter_subset_filter _ (subset_univ D))

theorem side_common (h : Thin A univ 8) (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (deg : (neighborsIn A univ x).card ≤ 5+i) (z : Point) (m : z ∈ D) :
    (neighborsIn A (neighborsIn A D x) z).card ≤ 2+i := by
  have sub : neighborsIn A (neighborsIn A D x) z ⊆ label A univ x z :=
    fun _ u => mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_neighbors.mp u).1).2,
      (mem_neighbors.mp u).2⟩
  have := LowPairs.common h (show x ≠ z from fun e => out (e.symm ▸ m)) deg (low z m) (by omega)
  have := card_le_card sub
  omega

theorem cross_bound (h : Thin A univ 8) (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (out' : y ∉ D) (deg : (neighborsIn A univ x).card ≤ 5+i) (e : A.Adj x y) :
    links A (neighborsIn A D y) (neighborsIn A D x) ≤ (neighborsIn A D y).card * (1+i) := by
  have each (z) (m : z ∈ neighborsIn A D y) :
      (neighborsIn A (neighborsIn A D x) z).card ≤ 1+i := by
    obtain ⟨d,a⟩ := mem_neighbors.mp m
    have sub : insert y (neighborsIn A (neighborsIn A D x) z) ⊆ label A univ x z := by
      intro w u
      rcases mem_insert.mp u with rfl|b
      · exact mem_label.mpr ⟨mem_univ _,e,a.symm⟩
      exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_neighbors.mp b).1).2,
        (mem_neighbors.mp b).2⟩
    have no : y ∉ neighborsIn A (neighborsIn A D x) z :=
      fun u => out' (mem_neighbors.mp (mem_neighbors.mp u).1).1
    have := LowPairs.common h (show x ≠ z from fun eq => out (eq.symm ▸ d)) deg (low z d) (by omega)
    have le := card_le_card sub
    rw [card_insert_of_notMem no] at le
    omega
  simpa only [links,sum_const,smul_eq_mul] using sum_le_sum each

theorem side_sum (h : Thin A univ 8) (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (deg : (neighborsIn A univ x).card ≤ 5+i) :
    links A (neighborsIn A D x) D ≤ (D.card - (neighborsIn A D x).card) * (2+i) := by
  let B := neighborsIn A D x
  have sub : B ⊆ D := filter_subset _ _
  have le := sum_le_sum (s := D \ B) fun z m => side_common h low out deg z (mem_sdiff.mp m).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub] at le
  have eq := links_add (G := A) (U := B) (show Disjoint (D \ B) B from sdiff_disjoint)
  rw [sdiff_union_of_subset sub,links_independent (side_ind h.tf D x),links_flip A D B] at eq
  change links A (D \ B) B ≤ _ at le
  change links A B D ≤ (D.card - B.card) * (2+i)
  exact eq.le.trans (by simpa only [add_zero] using le)

theorem union_links (A : SimpleGraph Point) (B C D : Finset Point) :
    links A (B ∪ C) D ≤ links A B D + links A C D := by
  have eq := links_add (G := A) (U := D) (show Disjoint (B \ C) C from sdiff_disjoint)
  rw [show B \ C ∪ C = B ∪ C by ext; simp only [mem_union,mem_sdiff]; tauto] at eq
  rw [eq]
  exact Nat.add_le_add_right (links_mono sdiff_subset) _

theorem union_degree (A : SimpleGraph Point) (B C : Finset Point) (z : Point) :
    (neighborsIn A (B ∪ C) z).card ≤
      (neighborsIn A B z).card + (neighborsIn A C z).card := by
  have sub : neighborsIn A (B ∪ C) z ⊆ neighborsIn A B z ∪ neighborsIn A C z := by
    intro w u
    obtain ⟨m,e⟩ := mem_neighbors.mp u
    rcases mem_union.mp m with b|c
    · exact mem_union_left _ (mem_neighbors.mpr ⟨b,e⟩)
    exact mem_union_right _ (mem_neighbors.mpr ⟨c,e⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem nonedge_mass (no : ¬ A.Adj x y) : mass A {x,y} = 0 := by
  have ind : Independent A {x,y} :=
    (ActiveCuts.one_independent A y).insert_of fun _ i => by rw [mem_singleton.mp i]; exact no
  exact links_independent ind

/-- Two adjacent remaining vertices have disjoint neighborhoods. -/
theorem last_two (tf : TriangleFreeOn A univ) (size : Z.card = 2) (five : S.card = 5)
    (limit : links A Z S ≤ 8) : mass A Z + 2 * links A Z S ≤ 16 := by
  have cap := LowPairs.mass_bound tf Z
  rw [size] at cap
  obtain ⟨v,w,d,eq⟩ := card_eq_two.mp size
  subst Z
  by_cases adj : A.Adj v w
  · have dis : Disjoint (neighborsIn A S v) (neighborsIn A S w) :=
      disjoint_left.mpr fun z a b => tf (mem_univ _) (mem_univ _) (mem_univ z)
        adj (mem_neighbors.mp a).2 (mem_neighbors.mp b).2
    have sub : neighborsIn A S v ∪ neighborsIn A S w ⊆ S :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have bound := card_le_card sub
    rw [card_union_of_disjoint dis] at bound
    rw [links,sum_pair d]
    omega
  rw [nonedge_mass adj]
  omega

end Erdos151.MarkSums.DoubleSides
