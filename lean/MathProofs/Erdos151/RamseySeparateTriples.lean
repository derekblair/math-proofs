import MathProofs.Erdos151.RamseyDoubleSides

/-! The two triples have at most i+j common neighbors. If they
miss a double, that double is unique and an overlap of their
neighborhoods gives a vertex of degree at most one on the doubles. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.MarkSums.DoubleSides

variable {A : SimpleGraph Point} {D : Finset Point} {x y : Point} {i j : ℕ}

theorem into_sides (h : Thin A univ 8) (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7)
    (out : x ∉ D) (out' : y ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j)
    (z : Point) (m : z ∈ D) :
    (neighborsIn A (neighborsIn A D x ∪ neighborsIn A D y) z).card ≤ 4+i+j := by
  have t := union_links A (neighborsIn A D x) (neighborsIn A D y) {z}
  rw [links_flip,links_flip A (neighborsIn A D x),links_flip A (neighborsIn A D y)] at t
  simp only [links,sum_singleton] at t
  have := side_common h low out dx z m
  have := side_common h low out' dy z m
  omega

private theorem proper_side (tf : TriangleFreeOn A univ) (size : D.card = 7)
    (pos : 0 < mass A D) (x : Point) : (neighborsIn A D x).card < 7 := by
  by_contra! many
  have eq := eq_of_subset_of_card_le (show neighborsIn A D x ⊆ D from filter_subset _ _)
    (by omega)
  have ind := side_ind tf D x
  rw [eq] at ind
  exact pos.ne' (links_independent ind)

private theorem overlap_bound (tf : TriangleFreeOn A univ) (size : D.card = 7)
    (hit : 0 < (neighborsIn A D x ∩ neighborsIn A D y).card) :
    mass A D ≤ 18 + 2 * (D \ (neighborsIn A D x ∪ neighborsIn A D y)).card := by
  obtain ⟨v,m⟩ := card_pos.mp hit
  obtain ⟨a,b⟩ := mem_inter.mp m
  have d := (mem_neighbors.mp a).1
  have sub : neighborsIn A D v ⊆ D \ (neighborsIn A D x ∪ neighborsIn A D y) := by
    intro z u
    obtain ⟨p,e⟩ := mem_neighbors.mp u
    exact mem_sdiff.mpr ⟨p,fun t => (mem_union.mp t).elim
      (fun r => side_ind tf D x a r e) (fun r => side_ind tf D y b r e)⟩
  have cap := LowPairs.mass_bound tf (D.erase v)
  rw [card_erase_of_mem d,size] at cap
  have := mass_erase A d
  have := card_le_card sub
  omega

private theorem separate_budget {a b c z i j M : ℕ} (ix : i ≤ 1) (iy : j ≤ 1)
    (ax : a < 7) (by' : b < 7) (size : a+b+z = 7+c) (small : c ≤ i+j)
    (cap : M ≤ 24) (need : 46+4*(i+j) ≤ 4*(a+b)+M)
    (overlap : 0 < c → M ≤ 18+2*z)
    (sides : M ≤ (7-a)*(2+i)+(7-b)*(2+j)+z*(4+i+j)) : False := by
  by_cases hit : 0 < c
  · have := overlap hit
    interval_cases i <;> interval_cases j <;> norm_num at * <;> omega
  interval_cases i <;> interval_cases j <;> norm_num at * <;> omega

theorem separate (h : Thin A univ 8) (size : D.card = 7)
    (low : ∀ z ∈ D, (neighborsIn A univ z).card ≤ 7) (ne : x ≠ y)
    (out : x ∉ D) (out' : y ∉ D)
    (dx : (neighborsIn A univ x).card ≤ 5+i) (dy : (neighborsIn A univ y).card ≤ 5+j)
    (ix : i ≤ 1) (iy : j ≤ 1) :
    4*((neighborsIn A D x).card+(neighborsIn A D y).card) + mass A D < 46+4*(i+j) := by
  by_contra! need
  let B := neighborsIn A D x
  let C := neighborsIn A D y
  let Z := D \ (B ∪ C)
  have sub : B ∪ C ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have small : (B ∩ C).card ≤ i+j := by
    have inc : B ∩ C ⊆ label A univ x y := fun _ m => mem_label.mpr
      ⟨mem_univ _,(mem_neighbors.mp (mem_inter.mp m).1).2,(mem_neighbors.mp (mem_inter.mp m).2).2⟩
    have := card_le_card inc
    have := LowPairs.common h ne dx dy (by omega)
    omega
  have count : B.card+C.card+Z.card = 7+(B ∩ C).card := by
    have : Z.card + (B ∪ C).card = D.card := card_sdiff_add_card_eq_card sub
    have := card_union_add_card_inter B C
    omega
  change 46+4*(i+j) ≤ 4*(B.card+C.card)+mass A D at need
  have cap := LowPairs.mass_bound h.tf D
  rw [size] at cap
  have pos : 0 < mass A D := by omega
  have few : Z.card ≤ 1 := by omega
  refine separate_budget ix iy (proper_side h.tf size pos x) (proper_side h.tf size pos y)
    count small (by omega) need (fun hit => overlap_bound h.tf size hit) ?_
  have zero := LowPairs.mass_bound h.tf Z
  have none : mass A Z = 0 := by
    have := Nat.pow_le_pow_left few 2
    omega
  have extra := sum_le_sum (s := Z) fun z m =>
    into_sides h low out out' dx dy z (mem_sdiff.mp m).1
  rw [sum_const,smul_eq_mul] at extra
  change links A Z (B ∪ C) ≤ Z.card * (4+i+j) at extra
  have sep : Disjoint Z (B ∪ C) := sdiff_disjoint
  have whole : Z ∪ (B ∪ C) = D := sdiff_union_of_subset sub
  have total := links_add (G := A) (U := D) sep
  have rem := links_split (G := A) (U := Z) sep
  rw [whole,links_self A D] at total
  rw [whole,links_self A Z,none] at rem
  have sx := side_sum h low out dx
  have sy := side_sum h low out' dy
  rw [size] at sx sy
  have := union_links A B C D
  unfold Z B C at *
  omega

end Erdos151.MarkSums.DoubleSides
