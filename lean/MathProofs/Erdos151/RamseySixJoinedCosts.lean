import MathProofs.Erdos151.RamseyTwoTriples

/-! Charge the ambient degree above five at each double mark.
For two adjacent triples of degree at most five, the other triple
already consumes one common neighbor at every point of a side. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.SixJoined

variable {A : SimpleGraph Point} {D B Z : Finset Point} {x y : Point}

def charge (A : SimpleGraph Point) (z : Point) : ℕ := (neighborsIn A univ z).card - 5

theorem degree (A : SimpleGraph Point) (z : Point) :
    (neighborsIn A univ z).card ≤ 5 + charge A z := by
  unfold charge
  omega

theorem cross (h : Thin A univ 8) (out : x ∉ D) (out' : y ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5) (e : A.Adj x y) :
    (neighborsIn A D y).card + links A (neighborsIn A D y) (neighborsIn A D x) ≤
      ∑ z ∈ neighborsIn A D y, charge A z := by
  have each (z) (m : z ∈ neighborsIn A D y) :
      1 + (neighborsIn A (neighborsIn A D x) z).card ≤ charge A z := by
    obtain ⟨d,a⟩ := mem_neighbors.mp m
    have sub : insert y (neighborsIn A (neighborsIn A D x) z) ⊆ label A univ x z := by
      intro w u
      rcases mem_insert.mp u with rfl|b
      · exact mem_label.mpr ⟨mem_univ _,e,a.symm⟩
      exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_neighbors.mp b).1).2,
        (mem_neighbors.mp b).2⟩
    have no : y ∉ neighborsIn A (neighborsIn A D x) z :=
      fun u => out' (mem_neighbors.mp (mem_neighbors.mp u).1).1
    have := LowPairs.common h (show x ≠ z from fun eq => out (eq.symm ▸ d))
      dx (degree A z) (by omega)
    have le := card_le_card sub
    rw [card_insert_of_notMem no] at le
    omega
  simpa only [links,sum_add_distrib,sum_const,smul_eq_mul,mul_one] using sum_le_sum each

theorem from_pair (h : Thin A univ 8) (out : x ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5) (sub : Z ⊆ D) :
    links A Z (neighborsIn A D x) ≤ ∑ z ∈ Z, charge A z := by
  apply sum_le_sum
  intro z m
  have inc : neighborsIn A (neighborsIn A D x) z ⊆ label A univ x z :=
    fun _ u => mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_neighbors.mp u).1).2,
      (mem_neighbors.mp u).2⟩
  have := LowPairs.common h (show x ≠ z from fun eq => out (eq.symm ▸ sub m))
    dx (degree A z) (by omega)
  have := card_le_card inc
  omega

/-- When the side itself has size two its members share the triple
in addition to any common neighbors among the two untouched doubles. -/
private theorem two_side (h : Thin A univ 8) (pair : Z.card = 2) (out : x ∉ Z)
    (size : B.card = 2) (side : ∀ z ∈ B, A.Adj x z) :
    links A Z B ≤ 1 + ∑ z ∈ B, charge A z := by
  obtain ⟨u,v,ne,rfl⟩ := card_eq_two.mp size
  have both : insert x (neighborsIn A Z u ∩ neighborsIn A Z v) ⊆ label A univ u v := by
    intro a m
    rcases mem_insert.mp m with rfl|b
    · exact mem_label.mpr ⟨mem_univ _,(side u (by simp)).symm,(side v (by simp)).symm⟩
    exact mem_label.mpr ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp b).1).2,
      (mem_neighbors.mp (mem_inter.mp b).2).2⟩
  have inc : neighborsIn A Z u ∪ neighborsIn A Z v ⊆ Z :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have cap := card_le_card both
  rw [card_insert_of_notMem (show x ∉ neighborsIn A Z u ∩ neighborsIn A Z v from
    fun m => out (mem_neighbors.mp (mem_inter.mp m).1).1)] at cap
  have := LowPairs.common h ne (degree A u) (degree A v) (by omega)
  have := card_le_card inc
  have := card_union_add_card_inter (neighborsIn A Z u) (neighborsIn A Z v)
  rw [links_flip,links,sum_pair ne,sum_pair ne]
  omega

theorem to_pair (h : Thin A univ 8) (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (pair : Z.card = 2) (sub : Z ⊆ D) (out : x ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5)
    (pay : (neighborsIn A D x).card ≤ ∑ z ∈ neighborsIn A D x, charge A z) :
    links A Z (neighborsIn A D x) ≤ 1 + ∑ z ∈ neighborsIn A D x, charge A z := by
  by_cases two : (neighborsIn A D x).card = 2
  · exact two_side h pair (fun m => out (sub m)) two (fun _ m => (mem_neighbors.mp m).2)
  have bound := links_le_card A Z (neighborsIn A D x)
  rw [pair] at bound
  have lim := sum_le_sum (s := Z) fun z m =>
    DoubleSides.side_common (i := 0) h low out dx z (sub m)
  rw [sum_const,smul_eq_mul,pair] at lim
  change links A Z (neighborsIn A D x) ≤ 2 * (2+0) at lim
  omega

end Erdos151.MarkSums.SixJoined
